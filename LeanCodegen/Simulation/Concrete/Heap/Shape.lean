/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Cases.ObjTag
import LeanCodegen.Simulation.Concrete.Call.Callee

/-!
# The heap-shape invariant of reachable source states

The local typing of the simulation (`SourceStateTyped`) records only the
generated C type of each local, so a local of an object type may hold any tagged payload or any
address. The code Lean emits relies on more: the discriminant of a `cases` on an inductive type
is a tagged payload below `UInt32.size` or the address of a constructor object (`lean_obj_tag`
reads its tag), and an object a program uses is live. This module states these facts as the
first field group of the shared heap invariant of the source states a run reaches, and proves
that every run of a checked body keeps it.

* `ConstructorLayout`, `ConstructorLayout.Matches`: the layout of a constructor (tag, object
  fields, machine-word fields, scalar bytes, from its `CtorInfo`) and the objects of that layout.
* `ObjectShape`, `ObjectShape.Holds heap shape value`: the shapes `live` (a tagged payload below
  `smallNatBound lean64`, or the address of an object of `heap`) and `constructor layouts` (any
  tagged payload below `UInt32.size`, or the address of an object of `heap` that matches one of
  `layouts`; the layouts restrict only the second case, so this is a structural approximation and
  not membership in a Lean inductive type).
* `ShapeContext`: a shape witness, the shape each local of a body is claimed to have; computed
  outside the kernel and checked by `codeShapeOk`.
* `HeapInvariant shapes state`: the shared heap invariant of a source state. Its first field
  group is the heap shape: every object lies below `next`, and every local holds a value of its
  claimed shape. It is stated over the source state alone (the persistent logical heap of the
  source semantics), so the counts, ownership and allocation-correspondence groups that relate it
  to the destructive heap of the target can be added as further fields.
* `ShapesKept heap heap'`, `ShapeStep state state'`: steps that keep every shape of the heap, the
  local reads and the bound `next`; allocation, the field updates of the impure syntax
  (`ObjectSet`, `USizeSet`, `ScalarSet`), `Increment`, `DecrementNonfinal` and heap growth
  (`LeanCodegen.Source.Model.Grow`) are such steps. `SetTag` is not: it may change the tag away
  from every layout.
* `ShapeSignature`, `ArgumentsShaped`, `CallsShaped`: the shapes of the parameters and of the
  result of every declaration of a module, and the calls that keep the shapes and return a value
  of the result shape of the callee, from arguments of its parameter shapes.
* `letShapeOk`, `codeShapeOk`, `checkModule`: the Boolean checker of a witness, decided by the
  kernel.
* `HeapInvariant.evalLet`: one `let` step of a checked value keeps the invariant;
  `HeapInvariant.exec`: every run of a checked body from a state with the invariant keeps the
  shapes of the heap and, when it returns, ends with its objects below `next` and returns a value
  of the result shape.
* `HeapInvariant.bindParams_enter`: the invariant at the entry of a callee, from arguments of the
  parameter shapes (the carried companion of `ModuleArgumentsTyped`).
* `closedCall_callsShaped`: the call knot; every closed call of a module whose bodies are
  checked keeps the shapes and returns a value of the result shape, over any primitives (those of
  `closeCalls P primitives` included).
* `HeapInvariant.objectTagDiscriminant`, `HeapInvariant.discriminantShape`: the discriminant of a
  local claimed to be a constructor value satisfies `ObjectTagDiscriminant`, the premise of the
  framed object `cases` steps (`Body/ObjTag.lean`).
-/

namespace LeanCodegen.Simulation.Concrete.Heap

open Lean
open Lean.Compiler.LCNF
open LeanCodegen

/-! ## Shapes -/

/-- The layout of one constructor: its tag and its numbers of object fields, machine-word scalar
fields and scalar bytes (the `cidx`, `size`, `usize` and `ssize` of its `CtorInfo`). -/
structure ConstructorLayout where
  /-- The constructor tag, `cidx`. -/
  tag : Nat
  /-- The number of object fields, `size`. -/
  objectFields : Nat
  /-- The number of machine-word scalar fields, `usize`. -/
  usizeFields : Nat
  /-- The number of scalar bytes, `ssize`. -/
  scalarBytes : Nat
  deriving DecidableEq

/-- The layout of the constructor `info`. -/
def ConstructorLayout.ofInfo (info : CtorInfo) : ConstructorLayout :=
  ⟨info.cidx, info.size, info.usize, info.ssize⟩

/-- `layout.Matches object`: the header tag of `object` is the tag of `layout`, and its payload is
a constructor payload with the field counts of `layout`. -/
def ConstructorLayout.Matches (layout : ConstructorLayout)
    (object : LeanCodegen.Runtime.HeapObject) : Prop :=
  object.header.tag = layout.tag ∧
    ∃ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes ∧
        objectFields.length = layout.objectFields ∧ usizeFields.length = layout.usizeFields ∧
        scalarBytes.length = layout.scalarBytes

/-- The shape of an object value the generated code relies on. -/
inductive ObjectShape where
  /-- A value the runtime treats as a Lean object: a tagged payload below
  `smallNatBound lean64`, or the address of an object of the heap. -/
  | live
  /-- A structural approximation of a value of an inductive type whose constructors have the
  layouts `layouts`: any tagged payload below `UInt32.size`, or the address of an object of the
  heap with a constructor payload that matches one of `layouts`. The layouts restrict only the
  second case: a tagged payload need not be the tag of a layout without fields (`tagged_zero`:
  `lean_box(0)` has every shape, even `constructor []`). The relation does not establish
  membership in a Lean inductive type; the simulation uses it only for the tag read of
  `lean_obj_tag` (`ObjectShape.Holds.objectTagDiscriminant`). -/
  | constructor (layouts : List ConstructorLayout)
  deriving DecidableEq

/-- `ObjectShape.Holds heap shape value`: `value` has the shape `shape` in `heap`. -/
inductive ObjectShape.Holds (heap : LeanCodegen.Runtime.Heap) :
    ObjectShape → LeanCodegen.Runtime.Value → Prop where
  | liveTagged (payload : Nat)
      (fits : payload < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64) :
      ObjectShape.Holds heap .live (.tagged payload)
  | liveHeap (address : LeanCodegen.Runtime.Address) (object : LeanCodegen.Runtime.HeapObject)
      (lookup : heap address = some object) :
      ObjectShape.Holds heap .live (.heap address)
  /-- Every tagged payload below `UInt32.size` has every constructor shape, whatever the
  layouts (none of them need have this tag or no fields): the shape is a structural
  approximation, not membership in an inductive type. -/
  | constructorTagged (layouts : List ConstructorLayout) (payload : Nat)
      (fits : payload < UInt32.size) :
      ObjectShape.Holds heap (.constructor layouts) (.tagged payload)
  | constructorHeap (layouts : List ConstructorLayout) (address : LeanCodegen.Runtime.Address)
      (object : LeanCodegen.Runtime.HeapObject) (lookup : heap address = some object)
      (layout : ConstructorLayout) (member : layout ∈ layouts) (matched : layout.Matches object) :
      ObjectShape.Holds heap (.constructor layouts) (.heap address)

/-- `first.le second`: every value of shape `first` has shape `second` (`ObjectShape.Holds.mono`):
a constructor value is live, and a constructor value of some layouts is one of more layouts. -/
def ObjectShape.le : ObjectShape → ObjectShape → Bool
  | .live, .live => true
  | .live, .constructor _ => false
  | .constructor _, .live => true
  | .constructor layouts, .constructor layouts' =>
      layouts.all fun layout => decide (layout ∈ layouts')

/-- `UInt32.size` is below `smallNatBound lean64`, the bound of the live tagged payloads. -/
theorem uint32Size_lt_smallNatBound :
    UInt32.size < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64 := by
  rw [LeanCodegen.Runtime.smallNatBound_lean64]
  decide

/-- A value of shape `first` has every shape above it. -/
theorem ObjectShape.Holds.mono {heap : LeanCodegen.Runtime.Heap} {first second : ObjectShape}
    {value : LeanCodegen.Runtime.Value} (order : first.le second = true)
    (holds : first.Holds heap value) : second.Holds heap value := by
  cases holds with
  | liveTagged payload fits =>
      cases second with
      | live => exact .liveTagged payload fits
      | constructor => simp [ObjectShape.le] at order
  | liveHeap address object lookup =>
      cases second with
      | live => exact .liveHeap address object lookup
      | constructor => simp [ObjectShape.le] at order
  | constructorTagged layouts payload fits =>
      cases second with
      | live => exact .liveTagged payload (Nat.lt_trans fits uint32Size_lt_smallNatBound)
      | constructor layouts' => exact .constructorTagged layouts' payload fits
  | constructorHeap layouts address object lookup layout member matched =>
      cases second with
      | live => exact .liveHeap address object lookup
      | constructor layouts' =>
          have contained := List.all_eq_true.mp order layout member
          exact .constructorHeap layouts' address object lookup layout
            (of_decide_eq_true contained) matched

/-- The tagged payload `0` (the erased value, `lean_box(0)`) has every shape, the constructor
shapes of every layout list included (`constructor []` too): the constructor shapes are a
structural approximation that admits every tagged payload below `UInt32.size`. -/
theorem ObjectShape.Holds.tagged_zero (heap : LeanCodegen.Runtime.Heap) :
    ∀ shape : ObjectShape, shape.Holds heap (.tagged 0)
  | .live => .liveTagged 0 (Nat.lt_trans (by decide) uint32Size_lt_smallNatBound)
  | .constructor layouts => .constructorTagged layouts 0 (by decide)

/-- `ShapeImplies first second`: the optional shape `first` guarantees the optional shape
`second`. No shape is required by `none`; `none` guarantees no shape. -/
def ShapeImplies : Option ObjectShape → Option ObjectShape → Bool
  | _, none => true
  | some first, some second => first.le second
  | none, some _ => false

/-- `Shaped heap shape value`: `value` has the shape `shape` in `heap`, when `shape` is one. -/
def Shaped (heap : LeanCodegen.Runtime.Heap) (shape : Option ObjectShape)
    (value : LeanCodegen.Runtime.Value) : Prop :=
  ∀ required, shape = some required → required.Holds heap value

/-- Every value has the optional shape `none`, in every heap. -/
theorem Shaped.none (heap : LeanCodegen.Runtime.Heap) (value : LeanCodegen.Runtime.Value) :
    Shaped heap none value :=
  fun _ absent => nomatch absent

/-- A value that has the shape `shape` in `heap` has the optional shape `some shape` there. -/
theorem Shaped.of_holds {heap : LeanCodegen.Runtime.Heap} {shape : ObjectShape}
    {value : LeanCodegen.Runtime.Value} (holds : shape.Holds heap value) :
    Shaped heap (some shape) value := by
  rintro required ⟨⟩
  exact holds

/-- The tagged payload `0` has every optional shape. -/
theorem Shaped.tagged_zero (heap : LeanCodegen.Runtime.Heap) (shape : Option ObjectShape) :
    Shaped heap shape (.tagged 0) :=
  fun required _ => ObjectShape.Holds.tagged_zero heap required

/-- A value with the optional shape `first` has every optional shape `second` that `first` implies
(`ShapeImplies first second = true`). -/
theorem Shaped.implies {heap : LeanCodegen.Runtime.Heap} {first second : Option ObjectShape}
    {value : LeanCodegen.Runtime.Value} (implies : ShapeImplies first second = true)
    (shaped : Shaped heap first value) : Shaped heap second value := by
  rintro required rfl
  cases first with
  | none => simp [ShapeImplies] at implies
  | some first =>
      simp only [ShapeImplies] at implies
      exact ObjectShape.Holds.mono implies (shaped first rfl)

/-! ## Heap steps that keep shapes -/

/-- `ShapesKept heap heap'`: every value that has a shape in `heap` has it in `heap'`. -/
def ShapesKept (heap heap' : LeanCodegen.Runtime.Heap) : Prop :=
  ∀ ⦃shape : ObjectShape⦄ ⦃value : LeanCodegen.Runtime.Value⦄,
    shape.Holds heap value → shape.Holds heap' value

/-- `ShapesKept` is reflexive: every heap keeps its own shapes. -/
theorem ShapesKept.refl (heap : LeanCodegen.Runtime.Heap) : ShapesKept heap heap :=
  fun _ _ holds => holds

/-- `ShapesKept` is transitive: `ShapesKept first second` and `ShapesKept second third` give
`ShapesKept first third`. -/
theorem ShapesKept.trans {first second third : LeanCodegen.Runtime.Heap}
    (kept : ShapesKept first second) (kept' : ShapesKept second third) :
    ShapesKept first third :=
  fun _ _ holds => kept' (kept holds)

/-- A value with an optional shape in `heap` has it in every heap `heap'` that keeps the shapes of
`heap` (`ShapesKept heap heap'`). -/
theorem Shaped.kept {heap heap' : LeanCodegen.Runtime.Heap} {shape : Option ObjectShape}
    {value : LeanCodegen.Runtime.Value} (kept : ShapesKept heap heap')
    (shaped : Shaped heap shape value) : Shaped heap' shape value :=
  fun required present => kept (shaped required present)

/-- A heap that keeps every object of `heap` at its address keeps the shapes. -/
theorem ShapesKept.of_lookup {heap heap' : LeanCodegen.Runtime.Heap}
    (lookup : ∀ address object, heap address = some object → heap' address = some object) :
    ShapesKept heap heap' := by
  intro shape value holds
  cases holds with
  | liveTagged payload fits => exact .liveTagged payload fits
  | liveHeap address object found => exact .liveHeap address object (lookup _ _ found)
  | constructorTagged layouts payload fits => exact .constructorTagged layouts payload fits
  | constructorHeap layouts address object found layout member matched =>
      exact .constructorHeap layouts address object (lookup _ _ found) layout member matched

/-- Inserting an object at an address without one keeps the shapes. -/
theorem ShapesKept.insert_fresh {heap : LeanCodegen.Runtime.Heap}
    {address : LeanCodegen.Runtime.Address} {object : LeanCodegen.Runtime.HeapObject}
    (fresh : heap address = none) : ShapesKept heap (heap.insert address object) := by
  refine ShapesKept.of_lookup fun candidate found lookup => ?_
  have different : candidate ≠ address := by
    rintro rfl
    rw [fresh] at lookup
    cases lookup
  exact (LeanCodegen.Runtime.Heap.insert_other _ _ _ _ different).trans lookup

/-- Replacing an object by one that matches every constructor layout the old one matches keeps
the shapes. -/
theorem ShapesKept.insert_replace {heap : LeanCodegen.Runtime.Heap}
    {address : LeanCodegen.Runtime.Address} {object object' : LeanCodegen.Runtime.HeapObject}
    (lookup : heap address = some object)
    (layouts : ∀ layout : ConstructorLayout, layout.Matches object → layout.Matches object') :
    ShapesKept heap (heap.insert address object') := by
  intro shape value holds
  cases holds with
  | liveTagged payload fits => exact .liveTagged payload fits
  | liveHeap candidate found found_lookup =>
      by_cases same : candidate = address
      · subst same
        exact .liveHeap _ object' (LeanCodegen.Runtime.Heap.insert_self _ _ _)
      · exact .liveHeap _ found
          ((LeanCodegen.Runtime.Heap.insert_other _ _ _ _ same).trans found_lookup)
  | constructorTagged shapeLayouts payload fits => exact .constructorTagged shapeLayouts payload fits
  | constructorHeap shapeLayouts candidate found found_lookup layout member matched =>
      by_cases same : candidate = address
      · subst same
        rw [lookup] at found_lookup
        cases found_lookup
        exact .constructorHeap shapeLayouts _ object' (LeanCodegen.Runtime.Heap.insert_self _ _ _)
          layout member (layouts layout matched)
      · exact .constructorHeap shapeLayouts _ found
          ((LeanCodegen.Runtime.Heap.insert_other _ _ _ _ same).trans found_lookup)
          layout member matched

/-- An object with the same header tag as `object` and, if `object` has a constructor payload, a
constructor payload with the same field counts, matches every layout `object` matches. -/
theorem ConstructorLayout.Matches.transfer {layout : ConstructorLayout}
    {object object' : LeanCodegen.Runtime.HeapObject} (matched : layout.Matches object)
    (tag : object'.header.tag = object.header.tag)
    (payload : ∀ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes →
        ∃ objectFields' usizeFields' scalarBytes',
          object'.payload = .constructor objectFields' usizeFields' scalarBytes' ∧
            objectFields'.length = objectFields.length ∧
            usizeFields'.length = usizeFields.length ∧
            scalarBytes'.length = scalarBytes.length) :
    layout.Matches object' := by
  obtain ⟨tagEq, objectFields, usizeFields, scalarBytes, found, objectCount, usizeCount,
    scalarCount⟩ := matched
  obtain ⟨objectFields', usizeFields', scalarBytes', found', objectCount', usizeCount',
    scalarCount'⟩ := payload objectFields usizeFields scalarBytes found
  exact ⟨tag.trans tagEq, objectFields', usizeFields', scalarBytes', found',
    objectCount'.trans objectCount, usizeCount'.trans usizeCount,
    scalarCount'.trans scalarCount⟩

/-- `ShapeStep state state'`: a step from `state` to `state'` that keeps the local reads and the
shapes of the heap (`ShapesKept`), and reaches a state whose objects lie below `next` from one
whose objects do. -/
structure ShapeStep (state state' : LeanCodegen.Runtime.State) : Prop where
  /-- Every value with a shape in the heap of `state` has it in the heap of `state'`. -/
  kept : ShapesKept state.heap state'.heap
  /-- Objects below `next` stay below `next`. -/
  belowNext : state.HeapBelowNext → state'.HeapBelowNext
  /-- Every local reads the same value. -/
  read_eq : ∀ localId, state'.read localId = state.read localId

/-- `ShapeStep` is reflexive: staying in `state` is a shape step. -/
theorem ShapeStep.refl (state : LeanCodegen.Runtime.State) : ShapeStep state state :=
  ⟨ShapesKept.refl _, id, fun _ => rfl⟩

/-- Allocation is a shape step from a state whose objects lie below `next`. -/
theorem ShapeStep.allocate {state : LeanCodegen.Runtime.State}
    (below : state.HeapBelowNext) (object : LeanCodegen.Runtime.HeapObject) :
    ShapeStep state (state.allocate object).1 := by
  refine ⟨ShapesKept.insert_fresh (address := state.next) ?_,
    fun _ => state.allocate_heapBelowNext object below, fun _ => rfl⟩
  cases fresh : state.heap state.next with
  | none => rfl
  | some found => exact absurd (below _ found fresh) (Nat.lt_irrefl _)

/-- Replacing an object of the heap by one that matches every constructor layout the old one
matches is a shape step. -/
theorem ShapeStep.replaceObject {state : LeanCodegen.Runtime.State}
    {address : LeanCodegen.Runtime.Address} {object object' : LeanCodegen.Runtime.HeapObject}
    (lookup : state.heap address = some object)
    (layouts : ∀ layout : ConstructorLayout, layout.Matches object → layout.Matches object') :
    ShapeStep state (state.replaceObject address object') := by
  refine ⟨ShapesKept.insert_replace lookup layouts, fun below => ?_, fun _ => rfl⟩
  intro candidate found found_lookup
  by_cases same : candidate = address
  · subst same
    exact below _ object lookup
  · exact below candidate found
      ((LeanCodegen.Runtime.Heap.insert_other _ _ _ _ same).symm.trans found_lookup)

/-- Heap growth (`Source.Model.Grow`) that keeps the local reads and the objects below `next`
is a shape step. -/
theorem ShapeStep.of_grow {state state' : LeanCodegen.Runtime.State}
    (grow : LeanCodegen.Source.Model.Grow state state') (below : state'.HeapBelowNext)
    (read_eq : ∀ localId, state'.read localId = state.read localId) :
    ShapeStep state state' :=
  ⟨ShapesKept.of_lookup grow.2, fun _ => below, read_eq⟩

/-- Writing an object field of a constructor payload. -/
theorem withObjectField_of_payload {object : LeanCodegen.Runtime.HeapObject}
    {objectFields : List LeanCodegen.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (index : Nat) (value : LeanCodegen.Runtime.Value) :
    object.withObjectField index value =
      { object with
        payload := .constructor (objectFields.set index value) usizeFields scalarBytes } := by
  unfold LeanCodegen.Runtime.HeapObject.withObjectField
  rw [payload]

/-- Writing a machine-word scalar field of a constructor payload. -/
theorem withUSizeField_of_payload {object : LeanCodegen.Runtime.HeapObject}
    {objectFields : List LeanCodegen.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (index : Nat) (value : UInt64) :
    object.withUSizeField index value =
      { object with
        payload := .constructor objectFields (usizeFields.set index value) scalarBytes } := by
  unfold LeanCodegen.Runtime.HeapObject.withUSizeField
  rw [payload]

/-- Writing scalar bytes of a constructor payload. -/
theorem withScalarBytes_of_payload {object : LeanCodegen.Runtime.HeapObject}
    {objectFields : List LeanCodegen.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (offset : Nat) (bytes : List UInt8) :
    object.withScalarBytes offset bytes =
      { object with
        payload := .constructor objectFields usizeFields
          (LeanCodegen.Runtime.replaceRange scalarBytes offset bytes) } := by
  unfold LeanCodegen.Runtime.HeapObject.withScalarBytes
  rw [payload]

/-- An object whose constructor payload is replaced by one with the same field counts matched
every layout the old object matches. -/
theorem ConstructorLayout.Matches.of_payload {layout : ConstructorLayout}
    {object : LeanCodegen.Runtime.HeapObject} {objectFields objectFields' : List LeanCodegen.Runtime.Value}
    {usizeFields usizeFields' : List UInt64} {scalarBytes scalarBytes' : List UInt8}
    (matched : layout.Matches object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (objectCount : objectFields'.length = objectFields.length)
    (usizeCount : usizeFields'.length = usizeFields.length)
    (scalarCount : scalarBytes'.length = scalarBytes.length) :
    layout.Matches
      { object with payload := .constructor objectFields' usizeFields' scalarBytes' } := by
  refine matched.transfer rfl ?_
  intro first second third found
  rw [payload] at found
  cases found
  exact ⟨objectFields', usizeFields', scalarBytes', rfl, objectCount, usizeCount, scalarCount⟩

/-- Writing an object field of a constructor object (`ObjectSet`) is a shape step: it replaces the
object by one with the same tag and field counts. -/
theorem ShapeStep.objectSet {object value : LeanCodegen.Runtime.Value} {index : Nat}
    {state state' : LeanCodegen.Runtime.State}
    (set : LeanCodegen.Runtime.ObjectSet object index value state state') :
    ShapeStep state state' := by
  cases set with
  | constructor lookup payload _ _ =>
      refine ShapeStep.replaceObject lookup fun _ matched => ?_
      rw [withObjectField_of_payload payload]
      exact matched.of_payload payload List.length_set rfl rfl

/-- Writing a machine-word scalar field of a constructor object (`USizeSet`) is a shape step: it
replaces the object by one with the same tag and field counts. -/
theorem ShapeStep.usizeSet {object value : LeanCodegen.Runtime.Value} {index : Nat}
    {state state' : LeanCodegen.Runtime.State}
    (set : LeanCodegen.Runtime.USizeSet object index value state state') :
    ShapeStep state state' := by
  cases set with
  | constructor lookup payload _ _ =>
      refine ShapeStep.replaceObject lookup fun _ matched => ?_
      rw [withUSizeField_of_payload payload]
      exact matched.of_payload payload rfl List.length_set rfl

/-- Writing a scalar into the byte region of a constructor object (`ScalarSet`) is a shape step: it
replaces the object by one with the same tag and field counts. -/
theorem ShapeStep.scalarSet {byteOrder : LeanCodegen.Runtime.ByteOrder}
    {object value : LeanCodegen.Runtime.Value} {index offset : Nat} {type : Expr}
    {state state' : LeanCodegen.Runtime.State}
    (set : LeanCodegen.Runtime.ScalarSet byteOrder object index offset value type state state') :
    ShapeStep state state' := by
  cases set with
  | constructor lookup payload _ _ _ bound =>
      refine ShapeStep.replaceObject lookup fun _ matched => ?_
      rw [withScalarBytes_of_payload payload]
      exact matched.of_payload payload rfl rfl
        (LeanCodegen.Runtime.List.length_replaceRange _ _ _ bound)

/-- An increment (`Increment`) is a shape step: it keeps the state or replaces only the reference
count of one object. -/
theorem ShapeStep.increment {value : LeanCodegen.Runtime.Value} {count : Nat}
    {check persistent : Bool} {state state' : LeanCodegen.Runtime.State}
    (increment : LeanCodegen.Runtime.Increment value count check persistent state state') :
    ShapeStep state state' := by
  cases increment with
  | persistent => exact ShapeStep.refl _
  | taggedChecked => exact ShapeStep.refl _
  | heap lookup =>
      exact ShapeStep.replaceObject lookup fun _ matched => matched.transfer rfl
        fun objectFields usizeFields scalarBytes found =>
          ⟨objectFields, usizeFields, scalarBytes, found, rfl, rfl, rfl⟩

/-- A non-final decrement (`DecrementNonfinal`) is a shape step: it keeps the state or replaces
only the count of one object. -/
theorem ShapeStep.decrementNonfinal {value : LeanCodegen.Runtime.Value}
    {check persistent : Bool} {knownObjects : Option Nat}
    {state state' : LeanCodegen.Runtime.State}
    (decrement :
      LeanCodegen.Runtime.DecrementNonfinal value check persistent knownObjects state state') :
    ShapeStep state state' := by
  cases decrement with
  | persistent => exact ShapeStep.refl _
  | taggedChecked => exact ShapeStep.refl _
  | heap lookup _ =>
      exact ShapeStep.replaceObject lookup fun _ matched => matched.transfer rfl
        fun objectFields usizeFields scalarBytes found =>
          ⟨objectFields, usizeFields, scalarBytes, found, rfl, rfl, rfl⟩

/-! ## The invariant -/

/-- A shape witness: the shape each local of a body is claimed to have (`none`: no claim). -/
abbrev ShapeContext := FVarId → Option ObjectShape

/-- `LocalsShaped shapes heap state`: every local of `state` holds a value of the shape `shapes`
claims for it, in `heap`. -/
def LocalsShaped (shapes : ShapeContext) (heap : LeanCodegen.Runtime.Heap)
    (state : LeanCodegen.Runtime.State) : Prop :=
  ∀ ⦃localId : FVarId⦄ ⦃value : LeanCodegen.Runtime.Value⦄,
    state.read localId = some value → Shaped heap (shapes localId) value

/-- Writing a value of the claimed shape keeps the locals shaped. -/
theorem LocalsShaped.write {shapes : ShapeContext} {heap : LeanCodegen.Runtime.Heap}
    {state : LeanCodegen.Runtime.State} {written : FVarId} {value : LeanCodegen.Runtime.Value}
    (locals : LocalsShaped shapes heap state) (shaped : Shaped heap (shapes written) value) :
    LocalsShaped shapes heap (state.write written value) := by
  intro localId found read
  rw [Runtime.State.read_write] at read
  split at read
  · rename_i same
    cases read
    cases LeanCodegen.EmitC.SemanticBridge.fvarId_eq_of_name_eq same
    exact shaped
  · exact locals read

/--
`HeapInvariant shapes state`: the shared heap invariant of the source state `state` under the
shape witness `shapes`. Its fields are the heap-shape group: every object of the heap lies below
the next address (so allocation is fresh), and every local holds a value of the shape `shapes`
claims for it. A constructor shape is a structural approximation: for a local that holds the
address of a heap object it fixes the tag and the field counts of the object to those of one of
its layouts; a local that holds a tagged payload is only bounded by `UInt32.size`, whatever the
layouts. It does not establish membership in a Lean inductive type.
-/
structure HeapInvariant (shapes : ShapeContext) (state : LeanCodegen.Runtime.State) : Prop where
  /-- Every object lies below `next`. -/
  heapBelowNext : state.HeapBelowNext
  /-- Every local holds a value of its claimed shape. -/
  localsShaped : LocalsShaped shapes state.heap state

/-- A shape step from a state with the invariant under `shapes` reaches a state with the invariant
under `shapes`. -/
theorem HeapInvariant.step {shapes : ShapeContext} {state state' : LeanCodegen.Runtime.State}
    (invariant : HeapInvariant shapes state) (step : ShapeStep state state') :
    HeapInvariant shapes state' :=
  ⟨step.belowNext invariant.heapBelowNext, fun localId _ read =>
    (invariant.localsShaped ((step.read_eq localId).symm.trans read)).kept step.kept⟩

/-- Writing to `written` a value that has, in the heap of `state`, the shape claimed for `written`
keeps the invariant. -/
theorem HeapInvariant.write {shapes : ShapeContext} {state : LeanCodegen.Runtime.State}
    {written : FVarId} {value : LeanCodegen.Runtime.Value}
    (invariant : HeapInvariant shapes state)
    (shaped : Shaped state.heap (shapes written) value) :
    HeapInvariant shapes (state.write written value) :=
  ⟨invariant.heapBelowNext, invariant.localsShaped.write shaped⟩

/-- A value with a constructor shape satisfies `ObjectTagDiscriminant`: it is a tagged payload
below `UInt32.size` or the address of an object of the heap with a constructor payload. -/
theorem ObjectShape.Holds.objectTagDiscriminant {state : LeanCodegen.Runtime.State}
    {layouts : List ConstructorLayout} {value : LeanCodegen.Runtime.Value}
    (holds : (ObjectShape.constructor layouts).Holds state.heap value) :
    LeanCodegen.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant state value := by
  cases holds with
  | constructorTagged _ payload fits => exact .tagged payload fits
  | constructorHeap _ address object lookup _ _ matched =>
      obtain ⟨_, objectFields, usizeFields, scalarBytes, payload, _⟩ := matched
      exact .heap address object lookup objectFields usizeFields scalarBytes payload

/-- **The discriminant of an object `cases`.** A local that the witness claims to be a
constructor value (of any layouts) holds, in every state with the invariant, a value that
satisfies `ObjectTagDiscriminant`: a tagged payload below `UInt32.size` or the address of an
object of the heap with a constructor payload. -/
theorem HeapInvariant.objectTagDiscriminant {shapes : ShapeContext}
    {state : LeanCodegen.Runtime.State} {discriminant : FVarId}
    {layouts : List ConstructorLayout} {value : LeanCodegen.Runtime.Value}
    (invariant : HeapInvariant shapes state)
    (shape : shapes discriminant = some (.constructor layouts))
    (read : state.read discriminant = some value) :
    LeanCodegen.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant state value :=
  (invariant.localsShaped read _ shape).objectTagDiscriminant

/-- **The premise `discriminantShape` of the framed object `cases` steps** (`Body/ObjTag.lean`),
in the form they quantify it, over the states with the invariant instead of all typed states:
when the witness claims a constructor shape for `discriminant`, every state with the invariant
that reads a value from `discriminant` satisfies `ObjectTagDiscriminant` for it. -/
theorem HeapInvariant.discriminantShape {shapes : ShapeContext} {discriminant : FVarId}
    {layouts : List ConstructorLayout}
    (shape : shapes discriminant = some (.constructor layouts)) :
    ∀ (sourceState : LeanCodegen.Runtime.State) (value : LeanCodegen.Runtime.Value),
      HeapInvariant shapes sourceState → sourceState.read discriminant = some value →
        LeanCodegen.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant
          sourceState value :=
  fun _ _ invariant read => invariant.objectTagDiscriminant shape read

/-! ## Signatures and calls -/

/-- The shapes of a module: the shape witness of the body of each declaration, by name (its
parameters included), and the shape of the result of each call, by the called name. -/
structure ShapeSignature where
  /-- The shape witness of the body of the declarations named `name`. -/
  locals : Name → ShapeContext
  /-- The shape of the result of a call of `name`. -/
  result : Name → Option ObjectShape

/-- `ParametersShaped context heap parameters arguments`: position by position, each argument has
the shape `context` claims for its parameter. Extra parameters or arguments impose nothing. -/
def ParametersShaped (context : ShapeContext) (heap : LeanCodegen.Runtime.Heap) :
    List (Param .impure) → List LeanCodegen.Runtime.Value → Prop
  | parameter :: parameters, argument :: arguments =>
      Shaped heap (context parameter.fvarId) argument ∧
        ParametersShaped context heap parameters arguments
  | _, _ => True

/-- The argument values `arguments` of a call of `name` have the parameter shapes of every
declaration of `P` named `name`; the carried companion of `ModuleArgumentsTyped`. -/
def ArgumentsShaped (P : List (Decl .impure)) (signature : ShapeSignature) (name : Name)
    (heap : LeanCodegen.Runtime.Heap) (arguments : List LeanCodegen.Runtime.Value) : Prop :=
  ∀ d ∈ P, d.name = name → ParametersShaped (signature.locals name) heap d.params.toList arguments

/-- `CallsShaped P signature calls`: every call of `calls` from a state whose objects lie below
`next`, on arguments with the parameter shapes of the called declarations, is a `ShapeStep` and
returns a value of the result shape of the called name. -/
def CallsShaped (P : List (Decl .impure)) (signature : ShapeSignature)
    (calls : Name → List LeanCodegen.Runtime.Value → LeanCodegen.Runtime.State →
      LeanCodegen.Runtime.State → LeanCodegen.Runtime.Value → Prop) : Prop :=
  ∀ name arguments state state' result, calls name arguments state state' result →
    ArgumentsShaped P signature name state.heap arguments → state.HeapBelowNext →
      ShapeStep state state' ∧ Shaped state'.heap (signature.result name) result

/-- A call relation contained in one with shaped calls has shaped calls. -/
theorem CallsShaped.mono {P : List (Decl .impure)} {signature : ShapeSignature}
    {calls calls' : Name → List LeanCodegen.Runtime.Value → LeanCodegen.Runtime.State →
      LeanCodegen.Runtime.State → LeanCodegen.Runtime.Value → Prop}
    (contained : ∀ name arguments state state' result,
      calls name arguments state state' result → calls' name arguments state state' result)
    (shaped : CallsShaped P signature calls') : CallsShaped P signature calls :=
  fun name arguments state state' result call =>
    shaped name arguments state state' result (contained _ _ _ _ _ call)

/-- The modeled externs of the top half (`LeanCodegen.Source.Model.Prim`) have shaped calls when the
signature claims no result shape for them. -/
theorem CallsShaped.prim {P : List (Decl .impure)} {signature : ShapeSignature}
    (results : ∀ name, name ∈ LeanCodegen.Source.primNames → signature.result name = none) :
    CallsShaped P signature LeanCodegen.Source.Model.Prim := by
  intro name arguments state state' result call _ below
  obtain ⟨step, below', read_eq⟩ := LeanCodegen.Source.Model.Prim.frame below call
  refine ⟨step.elim (fun grow => ShapeStep.of_grow grow below' read_eq) ShapeStep.increment, ?_⟩
  rw [results name (LeanCodegen.Source.Model.Prim.mem_primNames call)]
  exact Shaped.none _ _

/-! ## The checker -/

/-- The shape a literal value has: a natural number below `UInt32.size` is a tagged value, which
has every constructor shape (`.constructor []` implies every `.constructor layouts`), a larger
one and a string are live objects, and the unboxed scalars have no object shape. -/
def literalShape : LitValue → Option ObjectShape
  | .nat value => some (if value < UInt32.size then .constructor [] else .live)
  | .str _ => some .live
  | _ => none

/-- The shape an argument has: the erased argument is `lean_box(0)`, which has every constructor
shape, and a variable has the shape the witness claims. -/
def argumentShape (shapes : ShapeContext) : Arg .impure → Option ObjectShape
  | .erased => some (.constructor [])
  | .fvar localId => shapes localId
  | .type .. => none

/-- The arguments `arguments` have the shapes `context` claims for the parameters, position by
position. -/
def argumentsFit (shapes context : ShapeContext) :
    List (Param .impure) → List (Arg .impure) → Bool
  | parameter :: parameters, argument :: arguments =>
      ShapeImplies (argumentShape shapes argument) (context parameter.fvarId) &&
        argumentsFit shapes context parameters arguments
  | _, _ => true

/-- The arguments of a call of `name` fit the parameter shapes of every declaration of `P` named
`name`. -/
def callArgumentsFit (P : List (Decl .impure)) (signature : ShapeSignature)
    (shapes : ShapeContext) (name : Name) (arguments : List (Arg .impure)) : Bool :=
  P.all fun d =>
    d.name != name || argumentsFit shapes (signature.locals name) d.params.toList arguments

/-- The checker of one `let` value bound to `destination`: the value has the shape claimed for
`destination`. Covered: the erased value (any claim), literals, constructors (no claim, or as
many arguments as object fields, for a constructor with no runtime field an index below
`UInt32.size`, and a claim implied by the constructor's layout), `box` (a claim
implied by `live`), the projections, `unbox` and `isShared` (no claim), and full applications
whose arguments fit the parameter shapes of the callee and whose result shape implies the
claim. -/
def letShapeOk (P : List (Decl .impure)) (signature : ShapeSignature) (shapes : ShapeContext)
    (destination : FVarId) : LetValue .impure → Bool
  | .erased => true
  | .lit literal => ShapeImplies (literalShape literal) (shapes destination)
  | .ctor info arguments _ =>
      (shapes destination).isNone ||
        (arguments.size == info.size && (!info.isScalar || decide (info.cidx < UInt32.size)) &&
          ShapeImplies (some (.constructor [.ofInfo info])) (shapes destination))
  | .box .. => ShapeImplies (some .live) (shapes destination)
  | .oproj .. | .uproj .. | .sproj .. | .unbox .. | .isShared .. => (shapes destination).isNone
  | .fap name arguments .. =>
      callArgumentsFit P signature shapes name arguments.toList &&
        ShapeImplies (signature.result name) (shapes destination)
  | .fvar .. | .pap .. | .reset .. | .reuse .. | .proj .. | .const .. => false

mutual
/-- The checker of a body under the witness `shapes` with result shape `result`: every `let` is
checked by `letShapeOk`, every returned local has a claim that implies `result`, and the field
updates `oset`, `uset`, `sset` and the increments are allowed (they keep the tag and the field
counts of every object). Join points, `setTag`, `dec` and `del` are not covered. -/
def codeShapeOk (P : List (Decl .impure)) (signature : ShapeSignature) (shapes : ShapeContext)
    (result : Option ObjectShape) : Code .impure → Bool
  | .let declaration next =>
      letShapeOk P signature shapes declaration.fvarId declaration.value &&
        codeShapeOk P signature shapes result next
  | .cases ⟨_, _, _, alternatives⟩ => altsShapeOk P signature shapes result alternatives
  | .return localId => ShapeImplies (shapes localId) result
  | .unreach .. => true
  | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _
  | .inc _ _ _ _ next _ => codeShapeOk P signature shapes result next
  | .jp .. | .jmp .. | .fun .. | .setTag .. | .dec .. | .del .. => false
  termination_by structural code => code

/-- Every alternative is checked. -/
def altsShapeOk (P : List (Decl .impure)) (signature : ShapeSignature) (shapes : ShapeContext)
    (result : Option ObjectShape) : Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => altListShapeOk P signature shapes result alternatives
  termination_by structural alternatives => alternatives

/-- Every alternative of the list is checked. -/
def altListShapeOk (P : List (Decl .impure)) (signature : ShapeSignature)
    (shapes : ShapeContext) (result : Option ObjectShape) : List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      altShapeOk P signature shapes result alternative &&
        altListShapeOk P signature shapes result alternatives
  termination_by structural alternatives => alternatives

/-- The code of an alternative is checked. -/
def altShapeOk (P : List (Decl .impure)) (signature : ShapeSignature) (shapes : ShapeContext)
    (result : Option ObjectShape) : Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt _ code _ => codeShapeOk P signature shapes result code
  | .default code => codeShapeOk P signature shapes result code
  termination_by structural alternative => alternative
end

/-- The checker of a module: the body of every declaration is checked under the witness and the
result shape of its name. -/
def checkModule (P : List (Decl .impure)) (signature : ShapeSignature) : Bool :=
  P.all fun d => match d.value with
    | .code body => codeShapeOk P signature (signature.locals d.name) (signature.result d.name) body
    | .extern _ => true

/-- The bodies of the module `P` are checked under `signature`. -/
def ModuleShaped (P : List (Decl .impure)) (signature : ShapeSignature) : Prop :=
  ∀ d ∈ P, ∀ body, d.value = .code body →
    codeShapeOk P signature (signature.locals d.name) (signature.result d.name) body = true

/-- If `checkModule P signature` succeeds, `ModuleShaped P signature` holds: `codeShapeOk` accepts
the body of every declaration of `P` with a code body. -/
theorem checkModule_sound {P : List (Decl .impure)} {signature : ShapeSignature}
    (checked : checkModule P signature = true) : ModuleShaped P signature := by
  intro d member body value
  have := List.all_eq_true.mp checked d member
  simp only [value] at this
  exact this

/-- If `altListShapeOk` accepts a list of alternatives, `codeShapeOk` accepts the code of each of
them, under the same witness and result shape. -/
theorem altListShapeOk_mem {P : List (Decl .impure)} {signature : ShapeSignature}
    {shapes : ShapeContext} {result : Option ObjectShape} :
    ∀ {alternatives : List (Alt .impure)},
      altListShapeOk P signature shapes result alternatives = true →
        ∀ alternative ∈ alternatives,
          codeShapeOk P signature shapes result alternative.getCode = true
  | [], _, _, member => nomatch member
  | head :: tail, checked, alternative, member => by
      simp only [altListShapeOk, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · cases alternative with
        | alt _ _ _ impure => cases impure
        | ctorAlt _ code _ => simpa only [altShapeOk, Alt.getCode] using checked.1
        | default code => simpa only [altShapeOk, Alt.getCode] using checked.1
      · exact altListShapeOk_mem checked.2 alternative member

/-- If `codeShapeOk` accepts a `cases`, it accepts the code of each of its alternatives, under the
same witness and result shape. -/
theorem codeShapeOk_cases {P : List (Decl .impure)} {signature : ShapeSignature}
    {shapes : ShapeContext} {result : Option ObjectShape} {casesValue : Cases .impure}
    (checked : codeShapeOk P signature shapes result (.cases casesValue) = true) :
    ∀ alternative ∈ casesValue.alts.toList,
      codeShapeOk P signature shapes result alternative.getCode = true := by
  obtain ⟨_, _, _, ⟨alternatives⟩⟩ := casesValue
  simp only [codeShapeOk, altsShapeOk] at checked
  exact altListShapeOk_mem checked

/-! ## Soundness of the checker -/

/-- In a state with the invariant under `shapes`, if the arguments fit the parameter shapes of
`context` (`argumentsFit`), their values (`EvalArgs`) satisfy `ParametersShaped context` in the heap
of the state. -/
theorem argumentsFit_sound {primitives : LeanCodegen.Runtime.Primitives}
    {shapes context : ShapeContext} {state : LeanCodegen.Runtime.State}
    (invariant : HeapInvariant shapes state) :
    ∀ {parameters : List (Param .impure)} {arguments : List (Arg .impure)}
      {values : List (LeanCodegen.Runtime.model primitives).Value},
      argumentsFit shapes context parameters arguments = true →
      EvalArgs (LeanCodegen.Runtime.model primitives) state arguments values →
      ParametersShaped context state.heap parameters values
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, evaluation => by cases evaluation; trivial
  | parameter :: parameters, argument :: arguments, values, fit, evaluation => by
      cases evaluation with
      | cons head tail =>
          simp only [argumentsFit, Bool.and_eq_true] at fit
          refine ⟨Shaped.implies fit.1 ?_, argumentsFit_sound invariant fit.2 tail⟩
          cases head with
          | erased => exact Shaped.tagged_zero _ _
          | fvar read => exact invariant.localsShaped read

/-- In a state with the invariant under `shapes`, if the arguments of a call of `name` pass
`callArgumentsFit`, their values (`EvalArgs`) have the parameter shapes of every declaration of `P`
named `name` (`ArgumentsShaped`). -/
theorem callArgumentsFit_sound {primitives : LeanCodegen.Runtime.Primitives}
    {P : List (Decl .impure)} {signature : ShapeSignature} {shapes : ShapeContext}
    {state : LeanCodegen.Runtime.State} {name : Name} {arguments : List (Arg .impure)}
    {values : List LeanCodegen.Runtime.Value}
    (invariant : HeapInvariant shapes state)
    (fit : callArgumentsFit P signature shapes name arguments = true)
    (evaluation : EvalArgs (LeanCodegen.Runtime.model primitives) state arguments values) :
    ArgumentsShaped P signature name state.heap values := by
  intro d member named
  have := List.all_eq_true.mp fit d member
  simp only [named, bne_self_eq_false, Bool.false_or] at this
  exact argumentsFit_sound invariant this evaluation

/-- The literal relation of the 64-bit runtime is a shape step from a state whose objects lie
below `next`, and its result has the shape of the literal. -/
theorem literalEvaluation_shaped {literal : LitValue} {state state' : LeanCodegen.Runtime.State}
    {value : LeanCodegen.Runtime.Value}
    (evaluation : LeanCodegen.Runtime.LiteralEvaluation RuntimeLimits.lean64 literal state state'
      value)
    (below : state.HeapBelowNext) :
    ShapeStep state state' ∧ Shaped state'.heap (literalShape literal) value := by
  cases evaluation with
  | natImmediate small =>
      refine ⟨ShapeStep.refl _, Shaped.of_holds ?_⟩
      split
      · rename_i fits
        exact .constructorTagged _ _ fits
      · exact .liveTagged _ small
  | natMPZ large =>
      refine ⟨ShapeStep.allocate below _, Shaped.of_holds ?_⟩
      split
      · rename_i fits
        exact absurd (Nat.lt_trans fits uint32Size_lt_smallNatBound) (Nat.not_lt.mpr large)
      · exact .liveHeap _ _ (LeanCodegen.Runtime.State.allocate_lookup _ _)
  | string =>
      exact ⟨ShapeStep.allocate below _,
        Shaped.of_holds (.liveHeap _ _ (LeanCodegen.Runtime.State.allocate_lookup _ _))⟩
  | uint8 | uint16 | uint32 | uint64 | usize => exact ⟨ShapeStep.refl _, Shaped.none _ _⟩

/-- The boxing relation is a shape step from a state whose objects lie below `next`, and its
result is a live object. -/
theorem boxEvaluation_shaped {byteOrder : LeanCodegen.Runtime.ByteOrder} {type : Expr}
    {input value : LeanCodegen.Runtime.Value} {state state' : LeanCodegen.Runtime.State}
    (evaluation : LeanCodegen.Runtime.BoxEvaluation byteOrder type input state state' value)
    (below : state.HeapBelowNext) :
    ShapeStep state state' ∧ Shaped state'.heap (some .live) value := by
  have small : ∀ payload : Nat, payload < UInt32.size →
      Shaped state.heap (some .live) (.tagged payload) := fun payload fits =>
    Shaped.of_holds (.liveTagged payload (Nat.lt_trans fits uint32Size_lt_smallNatBound))
  cases evaluation with
  | uint8 => exact ⟨ShapeStep.refl _, small _ (Nat.lt_trans (UInt8.toNat_lt_size _) (by decide))⟩
  | uint16 =>
      exact ⟨ShapeStep.refl _, small _ (Nat.lt_trans (UInt16.toNat_lt_size _) (by decide))⟩
  | uint32 => exact ⟨ShapeStep.refl _, small _ (UInt32.toNat_lt_size _)⟩
  | uint64 | usize | float | float32 =>
      exact ⟨ShapeStep.allocate below _,
        Shaped.of_holds (.liveHeap _ _ (LeanCodegen.Runtime.State.allocate_lookup _ _))⟩

/-- Constructor allocation is a shape step from a state whose objects lie below `next`, and, on as
many values as the constructor has object fields, its result has the constructor shape of the
constructor's layout: an object of that layout, or, for a constructor with no runtime field, the
boxed scalar of its index when that index is below `UInt32.size`. -/
theorem constructorAllocation_shaped {info : CtorInfo} {values : List LeanCodegen.Runtime.Value}
    {state state' : LeanCodegen.Runtime.State} {value : LeanCodegen.Runtime.Value}
    (allocation : LeanCodegen.Runtime.ConstructorAllocation info values state state' value)
    (below : state.HeapBelowNext) :
    ShapeStep state state' ∧
      (values.length = info.size → (info.isScalar = false ∨ info.cidx < UInt32.size) →
        Shaped state'.heap (some (.constructor [.ofInfo info])) value) := by
  unfold LeanCodegen.Runtime.ConstructorAllocation at allocation
  split at allocation
  next scalar =>
    obtain ⟨rfl, rfl⟩ := allocation
    refine ⟨ShapeStep.refl _, fun _ fits => Shaped.of_holds (.constructorTagged _ _ ?_)⟩
    rcases fits with reference | fits
    · rw [scalar] at reference
      cases reference
    · exact fits
  have stateEq : state' =
      (state.allocate (LeanCodegen.Runtime.HeapObject.initialConstructor info values)).1 :=
    (congrArg Prod.fst allocation).symm
  have valueEq : value =
      (state.allocate (LeanCodegen.Runtime.HeapObject.initialConstructor info values)).2 :=
    (congrArg Prod.snd allocation).symm
  subst stateEq valueEq
  refine ⟨ShapeStep.allocate below _, fun count _ => Shaped.of_holds
    (.constructorHeap _ _ _ (LeanCodegen.Runtime.State.allocate_lookup _ _) _
      (List.mem_singleton_self _) ⟨rfl, _, _, _, rfl, count, ?_, ?_⟩)⟩
  · exact List.length_replicate
  · exact List.length_replicate

/-- One `let` step of a value accepted by `letShapeOk` from a state with the invariant: the step
is a `ShapeStep`, and its value has the shape claimed for the destination. The literal and boxing
primitives are the concrete relations, and the calls are shaped. -/
theorem letStep_shaped {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : LeanCodegen.Runtime.Primitives} {shapes : ShapeContext}
    {state state' : (LeanCodegen.Runtime.model primitives).State} {type : Expr}
    {destination : FVarId} {letValue : LetValue .impure}
    {value : (LeanCodegen.Runtime.model primitives).Value}
    (literal : LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : LeanCodegen.Runtime.BoxingRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    (ready : letShapeOk P signature shapes destination letValue = true)
    (invariant : HeapInvariant shapes state)
    (evaluation : EvalLet (LeanCodegen.Runtime.model primitives) state type letValue state' value) :
    ShapeStep state state' ∧ Shaped state'.heap (shapes destination) value := by
  have unclaimed : shapes destination = none →
      ∀ heap, Shaped heap (shapes destination) value := by
    intro absent heap
    rw [absent]
    exact Shaped.none _ _
  cases evaluation with
  | literal step =>
      obtain ⟨shapeStep, shaped⟩ :=
        literalEvaluation_shaped (literal _ _ _ _ step) invariant.heapBelowNext
      exact ⟨shapeStep, Shaped.implies ready shaped⟩
  | erased => exact ⟨ShapeStep.refl _, Shaped.tagged_zero _ _⟩
  | closureApply => simp [letShapeOk] at ready
  | constructor arguments allocation =>
      obtain ⟨step, shaped⟩ := constructorAllocation_shaped allocation invariant.heapBelowNext
      refine ⟨step, ?_⟩
      simp only [letShapeOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        decide_eq_true_eq] at ready
      rcases ready with absent | ⟨⟨count, fits⟩, implies⟩
      · exact unclaimed (Option.isNone_iff_eq_none.mp absent) _
      · exact Shaped.implies implies
          (shaped (arguments.length_eq.trans (Array.length_toList.trans count)) fits)
  | objectProjection _ projection =>
      cases LeanCodegen.Runtime.ObjectProjection.preservesState projection
      exact ⟨ShapeStep.refl _, unclaimed (by simpa [letShapeOk] using ready) _⟩
  | usizeProjection _ projection =>
      cases LeanCodegen.Runtime.USizeProjection.preservesState projection
      exact ⟨ShapeStep.refl _, unclaimed (by simpa [letShapeOk] using ready) _⟩
  | scalarProjection _ projection =>
      cases LeanCodegen.Runtime.ScalarProjection.preservesState projection
      exact ⟨ShapeStep.refl _, unclaimed (by simpa [letShapeOk] using ready) _⟩
  | fullApply hargs hcall =>
      simp only [letShapeOk, Bool.and_eq_true] at ready
      obtain ⟨step, shaped⟩ := calls _ _ _ _ _ hcall
        (callArgumentsFit_sound invariant ready.1 hargs) invariant.heapBelowNext
      exact ⟨step, Shaped.implies ready.2 shaped⟩
  | partialApply => simp [letShapeOk] at ready
  | reset => simp [letShapeOk] at ready
  | reuse => simp [letShapeOk] at ready
  | box _ hbox =>
      obtain ⟨step, shaped⟩ := boxEvaluation_shaped (boxing.box _ _ _ _ _ hbox)
        invariant.heapBelowNext
      exact ⟨step, Shaped.implies ready shaped⟩
  | unbox _ hunbox =>
      have unboxed := boxing.unbox _ _ _ _ _ hunbox
      cases unboxed <;>
        exact ⟨ShapeStep.refl _, unclaimed (by simpa [letShapeOk] using ready) _⟩
  | isShared _ shared =>
      cases LeanCodegen.Runtime.IsShared.preservesState shared
      exact ⟨ShapeStep.refl _, unclaimed (by simpa [letShapeOk] using ready) _⟩

/-- **A `let` step keeps the invariant.** From a state with the invariant, a `let` of a value
accepted by `letShapeOk` steps to a state whose write of the destination has the invariant. -/
theorem HeapInvariant.evalLet {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : LeanCodegen.Runtime.Primitives} {shapes : ShapeContext}
    {state state' : LeanCodegen.Runtime.State} {declaration : LetDecl .impure}
    {value : LeanCodegen.Runtime.Value}
    (literal : LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : LeanCodegen.Runtime.BoxingRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    (ready : letShapeOk P signature shapes declaration.fvarId declaration.value = true)
    (invariant : HeapInvariant shapes state)
    (evaluation : EvalLet (LeanCodegen.Runtime.model primitives) state declaration.type
      declaration.value state' value) :
    HeapInvariant shapes (state'.write declaration.fvarId value) := by
  obtain ⟨step, shaped⟩ := letStep_shaped literal boxing calls ready invariant evaluation
  exact (invariant.step step).write shaped

/-- The result of a run from `state` keeps the shapes of the heap of `state`, ends with its
objects below `next` and returns a value of the shape `result`; an unreachable result imposes
nothing. -/
def ReturnShaped {primitives : LeanCodegen.Runtime.Primitives} (result : Option ObjectShape)
    (state : LeanCodegen.Runtime.State) :
    ExecResult (LeanCodegen.Runtime.model primitives) → Prop
  | .returned value state' =>
      ShapesKept state.heap state'.heap ∧ state'.HeapBelowNext ∧ Shaped state'.heap result value
  | .unreachable _ => True

/-- If the heap of `state'` keeps the shapes of the heap of `state` (`ShapesKept`), an outcome that
is `ReturnShaped` from `state'` is `ReturnShaped` from `state`. -/
theorem ReturnShaped.prepend {primitives : LeanCodegen.Runtime.Primitives}
    {result : Option ObjectShape} {state state' : LeanCodegen.Runtime.State}
    {outcome : ExecResult (LeanCodegen.Runtime.model primitives)}
    (kept : ShapesKept state.heap state'.heap) (shaped : ReturnShaped result state' outcome) :
    ReturnShaped result state outcome := by
  cases outcome with
  | returned value final => exact ⟨kept.trans shaped.1, shaped.2.1, shaped.2.2⟩
  | unreachable => trivial

/-- **A checked body keeps the invariant.** Every run of a body accepted by `codeShapeOk` from a
state with the invariant, with the concrete literal and boxing relations and shaped calls, keeps
the shapes of the heap and, when it returns, ends with its objects below `next` and returns a
value of the result shape. -/
theorem HeapInvariant.exec {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : LeanCodegen.Runtime.Primitives} {shapes : ShapeContext}
    {result : Option ObjectShape}
    (literal : LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : LeanCodegen.Runtime.BoxingRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    {joins : JoinEnv} {state : (LeanCodegen.Runtime.model primitives).State}
    {code : Code .impure}
    {outcome : ExecResult (LeanCodegen.Runtime.model primitives)}
    (execution : Exec (LeanCodegen.Runtime.model primitives) joins state code outcome) :
    codeShapeOk P signature shapes result code = true → HeapInvariant shapes state →
      ReturnShaped result state outcome := by
  induction execution with
  | letStep evaluation _ next =>
      intro ready invariant
      simp only [codeShapeOk, Bool.and_eq_true] at ready
      obtain ⟨step, shaped⟩ := letStep_shaped literal boxing calls ready.1 invariant evaluation
      exact ReturnShaped.prepend step.kept (next ready.2 ((invariant.step step).write shaped))
  | joinPoint => intro ready; simp [codeShapeOk] at ready
  | jump => intro ready; simp [codeShapeOk] at ready
  | cases _ _ selection _ body =>
      intro ready invariant
      obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
      exact body (codeShapeOk_cases ready alternative member) invariant
  | «return» read =>
      intro ready invariant
      simp only [codeShapeOk] at ready
      exact ⟨ShapesKept.refl _, invariant.heapBelowNext,
        Shaped.implies ready (invariant.localsShaped read)⟩
  | unreachable => intro _ _; trivial
  | objectSet _ _ set _ next =>
      intro ready invariant
      simp only [codeShapeOk] at ready
      have step := ShapeStep.objectSet set
      exact ReturnShaped.prepend step.kept (next ready (invariant.step step))
  | usizeSet _ _ set _ next =>
      intro ready invariant
      simp only [codeShapeOk] at ready
      have step := ShapeStep.usizeSet set
      exact ReturnShaped.prepend step.kept (next ready (invariant.step step))
  | scalarSet _ _ set _ next =>
      intro ready invariant
      simp only [codeShapeOk] at ready
      have step := ShapeStep.scalarSet set
      exact ReturnShaped.prepend step.kept (next ready (invariant.step step))
  | setTag => intro ready; simp [codeShapeOk] at ready
  | increment _ increment _ next =>
      intro ready invariant
      simp only [codeShapeOk] at ready
      have step := ShapeStep.increment increment
      exact ReturnShaped.prepend step.kept (next ready (invariant.step step))
  | decrement => intro ready; simp [codeShapeOk] at ready
  | delete => intro ready; simp [codeShapeOk] at ready

/-! ## Entry and the call knot -/

/-- If `bindParams` binds `arguments` to `parameters` in `state` giving `entryState`, the arguments
have the parameter shapes of `context` (`ParametersShaped`) and the locals of `state` are shaped
(`LocalsShaped`), then `entryState` has the heap and `next` of `state` and its locals are shaped. -/
theorem bindParams_shaped {primitives : LeanCodegen.Runtime.Primitives}
    {context : ShapeContext} :
    ∀ {parameters : List (Param .impure)} {arguments : List LeanCodegen.Runtime.Value}
      {state entryState : LeanCodegen.Runtime.State},
      bindParams (LeanCodegen.Runtime.model primitives) parameters arguments state =
        some entryState →
      ParametersShaped context state.heap parameters arguments →
      LocalsShaped context state.heap state →
      entryState.heap = state.heap ∧ entryState.next = state.next ∧
        LocalsShaped context entryState.heap entryState
  | [], [], state, entryState, bound, _, shaped => by
      simp only [bindParams] at bound
      cases bound
      exact ⟨rfl, rfl, shaped⟩
  | [], _ :: _, _, _, bound, _, _ => by simp [bindParams] at bound
  | _ :: _, [], _, _, bound, _, _ => by simp [bindParams] at bound
  | parameter :: parameters, argument :: arguments, state, entryState, bound, fits, shaped => by
      simp only [bindParams] at bound
      simp only [ParametersShaped] at fits
      exact bindParams_shaped (state := state.write parameter.fvarId argument) bound fits.2
        (shaped.write fits.1)

/-- **Entry.** Binding arguments with the parameter shapes (`ParametersShaped`, the carried
companion of `ParametersTyped`) in the fresh frame `LeanCodegen.Source.Model.enter state` of a state whose
objects lie below `next` gives a state with the invariant. -/
theorem HeapInvariant.bindParams_enter {primitives : LeanCodegen.Runtime.Primitives}
    {context : ShapeContext} {parameters : List (Param .impure)}
    {arguments : List LeanCodegen.Runtime.Value} {state entryState : LeanCodegen.Runtime.State}
    (shaped : ParametersShaped context state.heap parameters arguments)
    (below : state.HeapBelowNext)
    (bound : bindParams (LeanCodegen.Runtime.model primitives) parameters arguments
      (LeanCodegen.Source.Model.enter state) = some entryState) :
    HeapInvariant context entryState := by
  obtain ⟨heap_eq, next_eq, shaped'⟩ :=
    bindParams_shaped (state := LeanCodegen.Source.Model.enter state) bound shaped
      (fun _ _ read => nomatch read)
  refine ⟨?_, shaped'⟩
  intro address object lookup
  rw [heap_eq] at lookup
  rw [next_eq]
  exact below address object lookup

/-- **The return of a call.** If the arguments bind in the fresh frame
`LeanCodegen.Source.Model.enter state` of the caller state `state` to `entryState`, and a run of
the callee body returns from `entryState` in `bodyState`, keeping the shapes of the heap and
ending with its objects below `next` (`ReturnShaped`, which `HeapInvariant.exec` gives for a body
accepted by `codeShapeOk`), then the call is a shape step from `state` to the caller state after
the return, `LeanCodegen.Source.Model.leave state bodyState`. -/
theorem ShapeStep.leave {primitives primitives' : LeanCodegen.Runtime.Primitives}
    {parameters : List (Param .impure)} {arguments : List LeanCodegen.Runtime.Value}
    {state entryState bodyState : LeanCodegen.Runtime.State} {result : Option ObjectShape}
    {value : LeanCodegen.Runtime.Value}
    (bound : bindParams (LeanCodegen.Runtime.model primitives) parameters arguments
      (LeanCodegen.Source.Model.enter state) = some entryState)
    (returned : ReturnShaped (primitives := primitives') result entryState
      (.returned value bodyState)) :
    ShapeStep state (LeanCodegen.Source.Model.leave state bodyState) := by
  obtain ⟨kept, below, _⟩ := returned
  rw [(LeanCodegen.Runtime.State.heap_next_of_bindParams bound).1] at kept
  exact ⟨kept, fun _ => below, fun _ => rfl⟩

/-- **The call knot.** If the literal and boxing primitives are the concrete relations, the
primitive calls `prim` are shaped and every body of `P` is checked (`ModuleShaped`), every closed
call of `P` over `prim` is shaped: from a state whose objects lie below `next`, on arguments with
the parameter shapes of the callee, it is a `ShapeStep` and returns a value of the callee's result
shape. With `primitives := Source.Model.prims` and `prim := Source.Model.prim` this is the closed
call relation of the top half (`Source.Model.Certificate.topHalf`). -/
theorem closedCall_callsShaped {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : LeanCodegen.Runtime.Primitives}
    {prim : Name → List LeanCodegen.Runtime.Value → LeanCodegen.Runtime.State →
      LeanCodegen.Runtime.State → LeanCodegen.Runtime.Value → Prop}
    (literal : LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : LeanCodegen.Runtime.BoxingRefinement primitives)
    (primitiveCalls : CallsShaped P signature prim)
    (module : ModuleShaped P signature) :
    CallsShaped P signature
      (LeanCodegen.Source.closedCall (rt := LeanCodegen.Runtime.model primitives) P prim
        LeanCodegen.Source.Model.enter LeanCodegen.Source.Model.leave) := by
  intro name arguments state state' result call
  refine LeanCodegen.Source.closedCall_induction (rt := LeanCodegen.Runtime.model primitives)
    (P := P) (prim := prim) (enter := LeanCodegen.Source.Model.enter)
    (leave := LeanCodegen.Source.Model.leave)
    (T := fun (name : Name) (arguments : List LeanCodegen.Runtime.Value)
      (state state' : LeanCodegen.Runtime.State) (result : LeanCodegen.Runtime.Value) =>
      ArgumentsShaped P signature name state.heap arguments → state.HeapBelowNext →
        ShapeStep state state' ∧ Shaped state'.heap (signature.result name) result)
    (fun name arguments state state' result primitive =>
      primitiveCalls name arguments state state' result primitive) ?_ call
  intro R _ refined d member body value arguments state entryState result bodyState bound
    execution shaped below
  have entry : HeapInvariant (signature.locals d.name) entryState :=
    HeapInvariant.bindParams_enter (shaped d member rfl) below bound
  have entryHeap : entryState.heap = state.heap :=
    (bindParams_shaped (context := signature.locals d.name) (state := LeanCodegen.Source.Model.enter state)
      bound (shaped d member rfl) (fun _ _ read => nomatch read)).1
  have run : ReturnShaped (primitives := { primitives with call := R })
      (signature.result d.name) entryState (.returned result bodyState) :=
    HeapInvariant.exec (primitives := { primitives with call := R }) literal
      ⟨boxing.box, boxing.unbox⟩ refined execution (module d member body value) entry
  obtain ⟨kept, below', resultShaped⟩ := run
  rw [entryHeap] at kept
  exact ⟨⟨kept, fun _ => below', fun _ => rfl⟩, resultShaped⟩

end LeanCodegen.Simulation.Concrete.Heap
