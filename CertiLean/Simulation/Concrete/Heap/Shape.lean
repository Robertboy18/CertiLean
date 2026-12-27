/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Ownership.SelectAlt
public import CertiLean.Simulation.Concrete.Call.Callee
public import CertiLean.Simulation.Concrete.Cases.ObjTag

import all Lean.Compiler.LCNF.Basic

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
  not membership in a Lean inductive type), `tree layouts recursive` (a value of `TreeHolds`
  below), and `fields positions` (any tagged payload below `UInt32.size`, or the address of an
  object of `heap` whose object field `index` has the shape `constructor fieldLayouts` when
  `positions.lookup index` is `some fieldLayouts`). `fieldShape`, `Shaped.field`: the read of an
  object field at a position of `recursive` of a tree value has the tree shape again, and the read
  of an object field at a position of a fields shape has the constructor shape of its layouts.
* `TreeHolds heap layouts recursive value`: a value of the shape `constructor layouts` whose object
  fields at the positions `recursive` are such values again, in every object reached that way (a
  structural approximation of the values of a recursive inductive type, such as a list and its
  tails). `TreeHolds.constructor`: such a value has the shape `constructor layouts`;
  `TreeHolds.mono`: and every tree shape of more layouts and fewer positions; `TreeHolds.field`:
  the read of an object field at a position of `recursive` (`ObjectProjection`) is such a value;
  `TreeHolds.of_lookup`, `TreeHolds.insert_replace`: a heap that keeps every object, or replaces
  one by an object with the same object fields that matches every layout the old one matches,
  keeps such values.
* `TreeAtHolds heap entries tag value`, the shape `treeAt entries tag`: the tree values whose
  recursive positions depend on the constructor. Each entry of `entries` is a layout with the
  positions of the object fields of that layout that are such values again; `tag`, when it is
  `some expected`, is the tag the object is known to have. The read of an object field at a
  position of every entry whose layout the object may have (`recursiveAt`) has the shape
  `treeAt entries none` (`fieldShape`, `Shaped.field`). Inside the alternative `ctorAlt info` of
  a `cases` on such a value its tag is `info.cidx` (`TreeAtHolds.narrow`), so the checker reads
  the fields of the discriminant there under the shape witness `altShapes` (`narrowAt`: the
  discriminant with the known tag `info.cidx`); `HeapInvariant.selected`: the alternative a
  `cases` selects keeps the invariant under its witness.
* `TypedHolds heap table type value`, the shape `typed table type`: the values of a family of
  types, each with the layouts of its constructors and, for each layout, the object-field
  positions that hold values of a type of the family with the index of that type (any tagged
  payload below `UInt32.size`, or an object of such a layout whose typed fields hold values of
  their types, at every depth). The read of an object field that every layout of the type that
  has the field gives the same type (`typedField`) has the typed shape of that type again
  (`fieldShape`, `Shaped.field`), so a chain of reads keeps the shape at every depth.
  `TypedHolds.of_lookup`, `TypedHolds.insert_replace`: as for `TreeHolds`.
* `ShapeContext`: a shape witness, the shape each local of a body is claimed to have; computed
  outside the kernel and checked by `codeShapeOk`.
* `HeapInvariant shapes state`: the shared heap invariant of a source state. Its first field
  group is the heap shape: every object lies below `next`, and every local holds a value of its
  claimed shape. It is stated over the source state alone (the persistent logical heap of the
  source semantics), so the counts, ownership and allocation-correspondence groups that relate it
  to the destructive heap of the target can be added as further fields.
* `ShapesKept heap heap'`, `ShapeStep state state'`: steps that keep every shape of the heap, the
  local reads and the bound `next`; allocation, the scalar field updates of the impure syntax
  (`USizeSet`, `ScalarSet`), `Increment`, `DecrementNonfinal` and heap growth
  (`CertiLean.Source.Model.Grow`) are such steps. `SetTag` is not: it may change the tag away
  from every layout; nor is `ObjectSet`: it may write a value that is not a tree value at a
  recursive position of a tree value.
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

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open Lean
open Lean.Compiler.LCNF
open CertiLean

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
    (object : CertiLean.Runtime.HeapObject) : Prop :=
  object.header.tag = layout.tag ∧
    ∃ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes ∧
        objectFields.length = layout.objectFields ∧ usizeFields.length = layout.usizeFields ∧
        scalarBytes.length = layout.scalarBytes

/-- `TreeHolds heap layouts recursive value`: `value` is a tagged payload below `UInt32.size` or the
address of an object of `heap` that matches one of `layouts`, and so is every object field of that
object at a position of `recursive`, recursively: the values of the shape `constructor layouts`
(`TreeHolds.constructor`) whose reads of those fields have it again (`TreeHolds.field`). -/
inductive TreeHolds (heap : CertiLean.Runtime.Heap) (layouts : List ConstructorLayout)
    (recursive : List Nat) : CertiLean.Runtime.Value → Prop where
  | tagged (payload : Nat) (fits : payload < UInt32.size) :
      TreeHolds heap layouts recursive (.tagged payload)
  | heap (address : CertiLean.Runtime.Address) (object : CertiLean.Runtime.HeapObject)
      (lookup : heap address = some object) (layout : ConstructorLayout)
      (member : layout ∈ layouts) (matched : layout.Matches object)
      (children : ∀ ⦃objectFields usizeFields scalarBytes⦄,
        object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ ⦃index field⦄, index ∈ recursive → objectFields[index]? = some field →
          TreeHolds heap layouts recursive field) :
      TreeHolds heap layouts recursive (.heap address)

/-- A heap that keeps every object of `heap` at its address keeps the tree values of `heap`. -/
theorem TreeHolds.of_lookup {heap heap' : CertiLean.Runtime.Heap}
    {layouts : List ConstructorLayout} {recursive : List Nat} {value : CertiLean.Runtime.Value}
    (lookup : ∀ address object, heap address = some object → heap' address = some object)
    (holds : TreeHolds heap layouts recursive value) : TreeHolds heap' layouts recursive value := by
  induction holds with
  | tagged payload fits => exact .tagged payload fits
  | heap address object found layout member matched _ children =>
      exact .heap address object (lookup _ _ found) layout member matched
        fun _ _ _ payload _ _ index field => children payload index field

/-- A tree value of `layouts` and `recursive` is one of more layouts and fewer positions. -/
theorem TreeHolds.mono {heap : CertiLean.Runtime.Heap}
    {layouts layouts' : List ConstructorLayout} {recursive recursive' : List Nat}
    {value : CertiLean.Runtime.Value}
    (layoutsSub : ∀ layout ∈ layouts, layout ∈ layouts')
    (recursiveSub : ∀ index ∈ recursive', index ∈ recursive)
    (holds : TreeHolds heap layouts recursive value) :
    TreeHolds heap layouts' recursive' value := by
  induction holds with
  | tagged payload fits => exact .tagged payload fits
  | heap address object found layout member matched _ children =>
      exact .heap address object found layout (layoutsSub layout member) matched
        fun _ _ _ payload _ _ index field => children payload (recursiveSub _ index) field

/-- The read of an object field at a recursive position of a tree value is a tree value. -/
theorem TreeHolds.field {state state' : CertiLean.Runtime.State}
    {layouts : List ConstructorLayout} {recursive : List Nat} {index : Nat}
    {value field : CertiLean.Runtime.Value}
    (holds : TreeHolds state.heap layouts recursive value) (position : index ∈ recursive)
    (projection : CertiLean.Runtime.ObjectProjection index value state state' field) :
    TreeHolds state.heap layouts recursive field := by
  cases projection with
  | constructor lookup payload found =>
      cases holds with
      | heap _ object' lookup' _ _ _ children =>
          rw [lookup] at lookup'
          cases lookup'
          exact children payload position found

/-- Replacing an object by one with the same object fields that matches every layout the old one
matches keeps the tree values. -/
theorem TreeHolds.insert_replace {heap : CertiLean.Runtime.Heap}
    {address : CertiLean.Runtime.Address} {object object' : CertiLean.Runtime.HeapObject}
    {layouts : List ConstructorLayout} {recursive : List Nat} {value : CertiLean.Runtime.Value}
    (lookup : heap address = some object)
    (layoutsKept : ∀ layout : ConstructorLayout, layout.Matches object → layout.Matches object')
    (fields : ∀ objectFields usizeFields scalarBytes,
      object'.payload = .constructor objectFields usizeFields scalarBytes →
        ∃ usizeFields' scalarBytes',
          object.payload = .constructor objectFields usizeFields' scalarBytes')
    (holds : TreeHolds heap layouts recursive value) :
    TreeHolds (heap.insert address object') layouts recursive value := by
  induction holds with
  | tagged payload fits => exact .tagged payload fits
  | heap candidate found found_lookup layout member matched _ children =>
      by_cases same : candidate = address
      · subst same
        rw [lookup] at found_lookup
        cases found_lookup
        refine .heap _ object' (CertiLean.Runtime.Heap.insert_self _ _ _) layout member
          (layoutsKept layout matched) fun objectFields usizeFields scalarBytes payload _ _
            index field => ?_
        obtain ⟨usizeFields', scalarBytes', payload'⟩ :=
          fields objectFields usizeFields scalarBytes payload
        exact children payload' index field
      · exact .heap _ found
          ((CertiLean.Runtime.Heap.insert_other _ _ _ _ same).trans found_lookup)
          layout member matched fun _ _ _ payload _ _ index field => children payload index field

/-- `TreeAtHolds heap entries tag value`: `value` is a tagged payload below `UInt32.size`, or the
address of an object of `heap` that matches the layout of an entry `(layout, positions)` of
`entries` and, when `tag` is `some expected`, has the tag `expected` (`layout.tag = expected`);
every object field of that object at a position of `positions` is such a value again, with no
known tag. Unlike `TreeHolds`, the recursive positions are those of the layout of each object: a
structural approximation of the values of a recursive inductive type whose constructors have
their recursive fields at different positions. -/
inductive TreeAtHolds (heap : CertiLean.Runtime.Heap)
    (entries : List (ConstructorLayout × List Nat)) :
    Option Nat → CertiLean.Runtime.Value → Prop where
  | tagged (tag : Option Nat) (payload : Nat) (fits : payload < UInt32.size) :
      TreeAtHolds heap entries tag (.tagged payload)
  | heap (tag : Option Nat) (address : CertiLean.Runtime.Address)
      (object : CertiLean.Runtime.HeapObject) (lookup : heap address = some object)
      (layout : ConstructorLayout) (positions : List Nat) (member : (layout, positions) ∈ entries)
      (matched : layout.Matches object)
      (known : ∀ expected, tag = some expected → expected = layout.tag)
      (children : ∀ ⦃objectFields usizeFields scalarBytes⦄,
        object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ ⦃index field⦄, index ∈ positions → objectFields[index]? = some field →
          TreeAtHolds heap entries none field) :
      TreeAtHolds heap entries tag (.heap address)

/-- `recursiveAt entries tag index`: `index` is a position of every entry of `entries` whose layout
an object of the known tag `tag` may have (every entry when `tag` is `none`, the entries of the
tag `expected` when it is `some expected`). -/
def recursiveAt (entries : List (ConstructorLayout × List Nat)) (tag : Option Nat) (index : Nat) :
    Bool :=
  entries.all fun entry => !(tag.all (· == entry.1.tag)) || decide (index ∈ entry.2)

/-- A heap that keeps every object of `heap` at its address keeps the values of `TreeAtHolds`. -/
theorem TreeAtHolds.of_lookup {heap heap' : CertiLean.Runtime.Heap}
    {entries : List (ConstructorLayout × List Nat)} {tag : Option Nat}
    {value : CertiLean.Runtime.Value}
    (lookup : ∀ address object, heap address = some object → heap' address = some object)
    (holds : TreeAtHolds heap entries tag value) : TreeAtHolds heap' entries tag value := by
  induction holds with
  | tagged tag payload fits => exact .tagged tag payload fits
  | heap tag address object found layout positions member matched known _ children =>
      exact .heap tag address object (lookup _ _ found) layout positions member matched known
        fun _ _ _ payload _ _ index field => children payload index field

/-- The read of an object field, at a position that `recursiveAt entries tag` allows, of a value of
`TreeAtHolds entries tag` is a value of `TreeAtHolds entries none`. -/
theorem TreeAtHolds.field {state state' : CertiLean.Runtime.State}
    {entries : List (ConstructorLayout × List Nat)} {tag : Option Nat} {index : Nat}
    {value field : CertiLean.Runtime.Value}
    (holds : TreeAtHolds state.heap entries tag value)
    (allowed : recursiveAt entries tag index = true)
    (projection : CertiLean.Runtime.ObjectProjection index value state state' field) :
    TreeAtHolds state.heap entries none field := by
  cases projection with
  | constructor lookup payload found =>
      cases holds with
      | heap tag _ object' lookup' layout positions member _ known children =>
          rw [lookup] at lookup'
          cases lookup'
          have covered := List.all_eq_true.mp allowed (layout, positions) member
          have tagged : (tag.all (· == layout.tag)) = true := by
            cases tag with
            | none => rfl
            | some expected => simp [Option.all, known expected rfl]
          simp only [tagged, Bool.not_true, Bool.false_or, decide_eq_true_eq] at covered
          exact children payload covered found

/-- The tag read of a `cases` on a value of `TreeAtHolds entries tag` (`Value.caseTag?`) gives a
tag the value has: it is a value of `TreeAtHolds entries (some observed)`. -/
theorem TreeAtHolds.narrow {state : CertiLean.Runtime.State}
    {entries : List (ConstructorLayout × List Nat)} {tag : Option Nat} {observed : Nat}
    {value : CertiLean.Runtime.Value}
    (holds : TreeAtHolds state.heap entries tag value)
    (tagRead : value.caseTag? state = some observed) :
    TreeAtHolds state.heap entries (some observed) value := by
  cases holds with
  | tagged _ payload fits => exact .tagged _ payload fits
  | heap _ address object lookup layout positions member matched _ children =>
      have read : object.header.tag = observed := by
        simpa [CertiLean.Runtime.Value.caseTag?, lookup] using tagRead
      exact .heap _ address object lookup layout positions member matched
        (fun _ same => by cases same; exact read.symm.trans matched.1) children

/-- A value of `TreeAtHolds entries tag` is one of `TreeAtHolds entries tag'` for every `tag'` that
`tag` gives: `none`, or `tag` itself. -/
theorem TreeAtHolds.retag {heap : CertiLean.Runtime.Heap}
    {entries : List (ConstructorLayout × List Nat)} {tag tag' : Option Nat}
    {value : CertiLean.Runtime.Value}
    (order : (tag'.all fun expected => decide (tag = some expected)) = true)
    (holds : TreeAtHolds heap entries tag value) : TreeAtHolds heap entries tag' value := by
  cases holds with
  | tagged _ payload fits => exact .tagged _ payload fits
  | heap _ address object lookup layout positions member matched known children =>
      refine .heap _ address object lookup layout positions member matched ?_ children
      intro expected same
      subst same
      simp only [Option.all, decide_eq_true_eq] at order
      exact known expected order

/-- Replacing an object by one with the same object fields that matches every layout the old one
matches keeps the values of `TreeAtHolds`. -/
theorem TreeAtHolds.insert_replace {heap : CertiLean.Runtime.Heap}
    {address : CertiLean.Runtime.Address} {object object' : CertiLean.Runtime.HeapObject}
    {entries : List (ConstructorLayout × List Nat)} {tag : Option Nat}
    {value : CertiLean.Runtime.Value}
    (lookup : heap address = some object)
    (layoutsKept : ∀ layout : ConstructorLayout, layout.Matches object → layout.Matches object')
    (fields : ∀ objectFields usizeFields scalarBytes,
      object'.payload = .constructor objectFields usizeFields scalarBytes →
        ∃ usizeFields' scalarBytes',
          object.payload = .constructor objectFields usizeFields' scalarBytes')
    (holds : TreeAtHolds heap entries tag value) :
    TreeAtHolds (heap.insert address object') entries tag value := by
  induction holds with
  | tagged tag payload fits => exact .tagged tag payload fits
  | heap tag candidate found found_lookup layout positions member matched known _ children =>
      by_cases same : candidate = address
      · subst same
        rw [lookup] at found_lookup
        cases found_lookup
        refine .heap tag _ object' (CertiLean.Runtime.Heap.insert_self _ _ _) layout positions
          member (layoutsKept layout matched) known
          fun objectFields usizeFields scalarBytes payload _ _ index field => ?_
        obtain ⟨usizeFields', scalarBytes', payload'⟩ :=
          fields objectFields usizeFields scalarBytes payload
        exact children payload' index field
      · exact .heap tag _ found
          ((CertiLean.Runtime.Heap.insert_other _ _ _ _ same).trans found_lookup)
          layout positions member matched known
          fun _ _ _ payload _ _ index field => children payload index field

/-- `TypedHolds heap table type value`: `value` is a tagged payload below `UInt32.size`, or the
address of an object of `heap` that matches the layout of an entry `(layout, children)` of the
type `type` of `table`, whose object field at each position `index` with `(index, child)` in
`children` is such a value of the type `child` again: a structural approximation of the values
of a family of inductive types, whose fields hold values of other types of the family, at every
depth. -/
inductive TypedHolds (heap : CertiLean.Runtime.Heap)
    (table : List (List (ConstructorLayout × List (Nat × Nat)))) :
    Nat → CertiLean.Runtime.Value → Prop where
  | tagged (type : Nat) (payload : Nat) (fits : payload < UInt32.size) :
      TypedHolds heap table type (.tagged payload)
  | heap (type : Nat) (address : CertiLean.Runtime.Address)
      (object : CertiLean.Runtime.HeapObject) (lookup : heap address = some object)
      (layout : ConstructorLayout) (children : List (Nat × Nat))
      (member : (layout, children) ∈ table[type]?.getD []) (matched : layout.Matches object)
      (fields : ∀ ⦃objectFields usizeFields scalarBytes⦄,
        object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ ⦃index child field⦄, (index, child) ∈ children → objectFields[index]? = some field →
          TypedHolds heap table child field) :
      TypedHolds heap table type (.heap address)

/-- A heap that keeps every object of `heap` at its address keeps the values of `TypedHolds`. -/
theorem TypedHolds.of_lookup {heap heap' : CertiLean.Runtime.Heap}
    {table : List (List (ConstructorLayout × List (Nat × Nat)))} {type : Nat}
    {value : CertiLean.Runtime.Value}
    (lookup : ∀ address object, heap address = some object → heap' address = some object)
    (holds : TypedHolds heap table type value) : TypedHolds heap' table type value := by
  induction holds with
  | tagged type payload fits => exact .tagged type payload fits
  | heap type address object found layout children member matched _ next =>
      exact .heap type address object (lookup _ _ found) layout children member matched
        fun _ _ _ payload _ _ _ position field => next payload position field

/-- Replacing an object by one with the same object fields that matches every layout the old one
matches keeps the values of `TypedHolds`. -/
theorem TypedHolds.insert_replace {heap : CertiLean.Runtime.Heap}
    {address : CertiLean.Runtime.Address} {object object' : CertiLean.Runtime.HeapObject}
    {table : List (List (ConstructorLayout × List (Nat × Nat)))} {type : Nat}
    {value : CertiLean.Runtime.Value}
    (lookup : heap address = some object)
    (layoutsKept : ∀ layout : ConstructorLayout, layout.Matches object → layout.Matches object')
    (fields : ∀ objectFields usizeFields scalarBytes,
      object'.payload = .constructor objectFields usizeFields scalarBytes →
        ∃ usizeFields' scalarBytes',
          object.payload = .constructor objectFields usizeFields' scalarBytes')
    (holds : TypedHolds heap table type value) :
    TypedHolds (heap.insert address object') table type value := by
  induction holds with
  | tagged type payload fits => exact .tagged type payload fits
  | heap type candidate found found_lookup layout children member matched _ next =>
      by_cases same : candidate = address
      · subst same
        rw [lookup] at found_lookup
        cases found_lookup
        refine .heap type _ object' (CertiLean.Runtime.Heap.insert_self _ _ _) layout children
          member (layoutsKept layout matched)
          fun objectFields usizeFields scalarBytes payload _ _ _ position field => ?_
        obtain ⟨usizeFields', scalarBytes', payload'⟩ :=
          fields objectFields usizeFields scalarBytes payload
        exact next payload' position field
      · exact .heap type _ found
          ((CertiLean.Runtime.Heap.insert_other _ _ _ _ same).trans found_lookup)
          layout children member matched
          fun _ _ _ payload _ _ _ position field => next payload position field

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
  /-- A tree value of the layouts `layouts` whose object fields at the positions `recursive` are
  tree values again (`TreeHolds`): it has the shape `constructor layouts`, and the read of an
  object field at a position of `recursive` has the shape again (`Shaped.field`). -/
  | tree (layouts : List ConstructorLayout) (recursive : List Nat)
  /-- A value whose object fields at the positions of `positions` have constructor shapes: any
  tagged payload below `UInt32.size`, or the address of an object of the heap whose object field
  `index`, when the object has a constructor payload with that field, has the shape
  `constructor fieldLayouts` whenever `positions.lookup index = some fieldLayouts`. It is the shape
  of a value of a structure (or of any type) whose fields are read and then cased on: the read of
  the object field `index` has the shape `constructor fieldLayouts` (`fieldShape`,
  `Shaped.field`). Like `PathShaped` of the claim contexts, it says nothing of the layout of the
  object itself. -/
  | fields (positions : List (Nat × List ConstructorLayout))
  /-- A value of `TreeAtHolds entries tag`: a tree value whose recursive positions are those of the
  layout of each object (the positions of its entry in `entries`), of the tag `expected` when
  `tag` is `some expected` (the discriminant inside the alternative of a `cases`, `narrowAt`). It
  has the shape `constructor` of the layouts of `entries`, and the read of an object field at a
  position that `recursiveAt entries tag` allows has the shape `treeAt entries none` again
  (`fieldShape`, `Shaped.field`). -/
  | treeAt (entries : List (ConstructorLayout × List Nat)) (tag : Option Nat)
  /-- A value of `TypedHolds table type`. -/
  | typed (table : List (List (ConstructorLayout × List (Nat × Nat)))) (type : Nat)
  deriving DecidableEq

/-- `ObjectShape.Holds heap shape value`: `value` has the shape `shape` in `heap`. -/
inductive ObjectShape.Holds (heap : CertiLean.Runtime.Heap) :
    ObjectShape → CertiLean.Runtime.Value → Prop where
  | liveTagged (payload : Nat)
      (fits : payload < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64) :
      ObjectShape.Holds heap .live (.tagged payload)
  | liveHeap (address : CertiLean.Runtime.Address) (object : CertiLean.Runtime.HeapObject)
      (lookup : heap address = some object) :
      ObjectShape.Holds heap .live (.heap address)
  /-- Every tagged payload below `UInt32.size` has every constructor shape, whatever the
  layouts (none of them need have this tag or no fields): the shape is a structural
  approximation, not membership in an inductive type. -/
  | constructorTagged (layouts : List ConstructorLayout) (payload : Nat)
      (fits : payload < UInt32.size) :
      ObjectShape.Holds heap (.constructor layouts) (.tagged payload)
  | constructorHeap (layouts : List ConstructorLayout) (address : CertiLean.Runtime.Address)
      (object : CertiLean.Runtime.HeapObject) (lookup : heap address = some object)
      (layout : ConstructorLayout) (member : layout ∈ layouts) (matched : layout.Matches object) :
      ObjectShape.Holds heap (.constructor layouts) (.heap address)
  | tree (layouts : List ConstructorLayout) (recursive : List Nat)
      (value : CertiLean.Runtime.Value) (holds : TreeHolds heap layouts recursive value) :
      ObjectShape.Holds heap (.tree layouts recursive) value
  | fieldsTagged (positions : List (Nat × List ConstructorLayout)) (payload : Nat)
      (fits : payload < UInt32.size) :
      ObjectShape.Holds heap (.fields positions) (.tagged payload)
  | fieldsHeap (positions : List (Nat × List ConstructorLayout))
      (address : CertiLean.Runtime.Address) (object : CertiLean.Runtime.HeapObject)
      (lookup : heap address = some object)
      (children : ∀ ⦃objectFields usizeFields scalarBytes⦄,
        object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ ⦃index fieldLayouts field⦄, positions.lookup index = some fieldLayouts →
          objectFields[index]? = some field →
            ObjectShape.Holds heap (.constructor fieldLayouts) field) :
      ObjectShape.Holds heap (.fields positions) (.heap address)
  | treeAt (entries : List (ConstructorLayout × List Nat)) (tag : Option Nat)
      (value : CertiLean.Runtime.Value) (holds : TreeAtHolds heap entries tag value) :
      ObjectShape.Holds heap (.treeAt entries tag) value
  | typed (table : List (List (ConstructorLayout × List (Nat × Nat)))) (type : Nat)
      (value : CertiLean.Runtime.Value) (holds : TypedHolds heap table type value) :
      ObjectShape.Holds heap (.typed table type) value

/-- `first.le second`: every value of shape `first` has shape `second` (`ObjectShape.Holds.mono`):
a constructor value is live, and a constructor value of some layouts is one of more layouts; a
tree value is live, a constructor value of more layouts, and a tree value of more layouts and
fewer recursive positions; a value of a fields shape is live and a value of the fields shape of
the same positions; a value of a `treeAt` shape is live, a constructor value of the layouts of its
entries, and a value of the `treeAt` shape of the same entries with no known tag or the same
one; a value of a `typed` shape is live, a constructor value of the layouts of its type, and a
value of the same typed shape. -/
def ObjectShape.le : ObjectShape → ObjectShape → Bool
  | .live, .live => true
  | .live, .constructor _ => false
  | .live, .tree _ _ => false
  | .live, .fields _ => false
  | .constructor _, .live => true
  | .constructor layouts, .constructor layouts' =>
      layouts.all fun layout => decide (layout ∈ layouts')
  | .constructor _, .tree _ _ => false
  | .constructor _, .fields _ => false
  | .tree _ _, .live => true
  | .tree layouts _, .constructor layouts' =>
      layouts.all fun layout => decide (layout ∈ layouts')
  | .tree layouts recursive, .tree layouts' recursive' =>
      (layouts.all fun layout => decide (layout ∈ layouts')) &&
        recursive'.all fun index => decide (index ∈ recursive)
  | .tree _ _, .fields _ => false
  | .fields _, .live => true
  | .fields _, .constructor _ => false
  | .fields _, .tree _ _ => false
  | .fields positions, .fields positions' => decide (positions' = positions)
  | .live, .treeAt _ _ => false
  | .constructor _, .treeAt _ _ => false
  | .tree _ _, .treeAt _ _ => false
  | .fields _, .treeAt _ _ => false
  | .treeAt _ _, .live => true
  | .treeAt entries _, .constructor layouts' =>
      entries.all fun entry => decide (entry.1 ∈ layouts')
  | .treeAt _ _, .tree _ _ => false
  | .treeAt _ _, .fields _ => false
  | .treeAt entries tag, .treeAt entries' tag' =>
      decide (entries' = entries) && tag'.all fun expected => decide (tag = some expected)
  | .live, .typed _ _ => false
  | .constructor _, .typed _ _ => false
  | .tree _ _, .typed _ _ => false
  | .fields _, .typed _ _ => false
  | .treeAt _ _, .typed _ _ => false
  | .typed _ _, .live => true
  | .typed table type, .constructor layouts' =>
      (table[type]?.getD []).all fun entry => decide (entry.1 ∈ layouts')
  | .typed _ _, .tree _ _ => false
  | .typed _ _, .fields _ => false
  | .typed _ _, .treeAt _ _ => false
  | .typed table type, .typed table' type' => decide (table' = table) && decide (type' = type)

/-- `UInt32.size` is below `smallNatBound lean64`, the bound of the live tagged payloads. -/
theorem uint32Size_lt_smallNatBound :
    UInt32.size < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 := by
  rw [CertiLean.Runtime.smallNatBound_lean64]
  decide

/-- A value of shape `first` has every shape above it. -/
theorem ObjectShape.Holds.mono {heap : CertiLean.Runtime.Heap} {first second : ObjectShape}
    {value : CertiLean.Runtime.Value} (order : first.le second = true)
    (holds : first.Holds heap value) : second.Holds heap value := by
  cases holds with
  | liveTagged payload fits =>
      cases second with
      | live => exact .liveTagged payload fits
      | constructor => simp [ObjectShape.le] at order
      | tree => simp [ObjectShape.le] at order
      | fields => simp [ObjectShape.le] at order
      | treeAt => simp [ObjectShape.le] at order
      | typed => simp [ObjectShape.le] at order
  | liveHeap address object lookup =>
      cases second with
      | live => exact .liveHeap address object lookup
      | constructor => simp [ObjectShape.le] at order
      | tree => simp [ObjectShape.le] at order
      | fields => simp [ObjectShape.le] at order
      | treeAt => simp [ObjectShape.le] at order
      | typed => simp [ObjectShape.le] at order
  | constructorTagged layouts payload fits =>
      cases second with
      | live => exact .liveTagged payload (Nat.lt_trans fits uint32Size_lt_smallNatBound)
      | constructor layouts' => exact .constructorTagged layouts' payload fits
      | tree => simp [ObjectShape.le] at order
      | fields => simp [ObjectShape.le] at order
      | treeAt => simp [ObjectShape.le] at order
      | typed => simp [ObjectShape.le] at order
  | constructorHeap layouts address object lookup layout member matched =>
      cases second with
      | live => exact .liveHeap address object lookup
      | constructor layouts' =>
          have contained := List.all_eq_true.mp order layout member
          exact .constructorHeap layouts' address object lookup layout
            (of_decide_eq_true contained) matched
      | tree => simp [ObjectShape.le] at order
      | fields => simp [ObjectShape.le] at order
      | treeAt => simp [ObjectShape.le] at order
      | typed => simp [ObjectShape.le] at order
  | tree layouts recursive value holds =>
      cases second with
      | live =>
          cases holds with
          | tagged payload fits =>
              exact .liveTagged payload (Nat.lt_trans fits uint32Size_lt_smallNatBound)
          | heap address object lookup => exact .liveHeap address object lookup
      | constructor layouts' =>
          cases holds with
          | tagged payload fits => exact .constructorTagged layouts' payload fits
          | heap address object lookup layout member matched =>
              have contained := List.all_eq_true.mp order layout member
              exact .constructorHeap layouts' address object lookup layout
                (of_decide_eq_true contained) matched
      | tree layouts' recursive' =>
          simp only [ObjectShape.le, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at order
          exact .tree layouts' recursive' value (holds.mono order.1 order.2)
      | fields => simp [ObjectShape.le] at order
      | treeAt => simp [ObjectShape.le] at order
      | typed => simp [ObjectShape.le] at order
  | fieldsTagged positions payload fits =>
      cases second with
      | live => exact .liveTagged payload (Nat.lt_trans fits uint32Size_lt_smallNatBound)
      | constructor => simp [ObjectShape.le] at order
      | tree => simp [ObjectShape.le] at order
      | fields positions' => exact .fieldsTagged positions' payload fits
      | treeAt => simp [ObjectShape.le] at order
      | typed => simp [ObjectShape.le] at order
  | fieldsHeap positions address object lookup children =>
      cases second with
      | live => exact .liveHeap address object lookup
      | constructor => simp [ObjectShape.le] at order
      | tree => simp [ObjectShape.le] at order
      | fields positions' =>
          simp only [ObjectShape.le, decide_eq_true_eq] at order
          subst order
          exact .fieldsHeap _ address object lookup children
      | treeAt => simp [ObjectShape.le] at order
      | typed => simp [ObjectShape.le] at order
  | treeAt entries tag value holds =>
      cases second with
      | live =>
          cases holds with
          | tagged _ payload fits =>
              exact .liveTagged payload (Nat.lt_trans fits uint32Size_lt_smallNatBound)
          | heap _ address object lookup => exact .liveHeap address object lookup
      | constructor layouts' =>
          cases holds with
          | tagged _ payload fits => exact .constructorTagged layouts' payload fits
          | heap _ address object lookup layout positions member matched =>
              have contained := List.all_eq_true.mp order (layout, positions) member
              exact .constructorHeap layouts' address object lookup layout
                (of_decide_eq_true contained) matched
      | tree => simp [ObjectShape.le] at order
      | fields => simp [ObjectShape.le] at order
      | treeAt entries' tag' =>
          simp only [ObjectShape.le, Bool.and_eq_true, decide_eq_true_eq] at order
          obtain ⟨rfl, order⟩ := order
          exact .treeAt _ _ value (holds.retag order)
      | typed => simp [ObjectShape.le] at order
  | typed table type value holds =>
      cases second with
      | live =>
          cases holds with
          | tagged _ payload fits =>
              exact .liveTagged payload (Nat.lt_trans fits uint32Size_lt_smallNatBound)
          | heap _ address object lookup => exact .liveHeap address object lookup
      | constructor layouts' =>
          cases holds with
          | tagged _ payload fits => exact .constructorTagged layouts' payload fits
          | heap _ address object lookup layout children member matched =>
              have contained := List.all_eq_true.mp order (layout, children) member
              exact .constructorHeap layouts' address object lookup layout
                (of_decide_eq_true contained) matched
      | tree => simp [ObjectShape.le] at order
      | fields => simp [ObjectShape.le] at order
      | treeAt => simp [ObjectShape.le] at order
      | typed table' type' =>
          simp only [ObjectShape.le, Bool.and_eq_true, decide_eq_true_eq] at order
          obtain ⟨rfl, rfl⟩ := order
          exact .typed _ _ value holds

/-- The tagged payload `0` (the erased value, `lean_box(0)`) has every shape, the constructor
shapes of every layout list included (`constructor []` too): the constructor shapes are a
structural approximation that admits every tagged payload below `UInt32.size`. -/
theorem ObjectShape.Holds.tagged_zero (heap : CertiLean.Runtime.Heap) :
    ∀ shape : ObjectShape, shape.Holds heap (.tagged 0)
  | .live => .liveTagged 0 (Nat.lt_trans (by decide) uint32Size_lt_smallNatBound)
  | .constructor layouts => .constructorTagged layouts 0 (by decide)
  | .tree layouts recursive => .tree layouts recursive _ (.tagged 0 (by decide))
  | .fields positions => .fieldsTagged positions 0 (by decide)
  | .treeAt entries tag => .treeAt entries tag _ (.tagged tag 0 (by decide))
  | .typed table type => .typed table type _ (.tagged type 0 (by decide))

/-- A tree value of `layouts` has the shape `constructor layouts`. -/
theorem TreeHolds.constructor {heap : CertiLean.Runtime.Heap}
    {layouts : List ConstructorLayout} {recursive : List Nat} {value : CertiLean.Runtime.Value}
    (holds : TreeHolds heap layouts recursive value) :
    (ObjectShape.constructor layouts).Holds heap value := by
  cases holds with
  | tagged payload fits => exact .constructorTagged layouts payload fits
  | heap address object lookup layout member matched _ =>
      exact .constructorHeap layouts address object lookup layout member matched

/-- `typedField entries index`: the type of the object field `index` that every entry of
`entries` whose layout has that field gives it, when the first entry that types it gives one and
all agree. -/
def typedField (entries : List (ConstructorLayout × List (Nat × Nat))) (index : Nat) :
    Option Nat :=
  match entries.findSome? (fun entry => entry.2.lookup index) with
  | some child =>
      if entries.all (fun entry => !decide (index < entry.1.objectFields) ||
          entry.2.lookup index == some child) then some child else none
  | none => none

/-- A field that `typedField entries` types has that type in the entry of every layout of
`entries` that has the field. -/
theorem typedField_mem {entries : List (ConstructorLayout × List (Nat × Nat))} {index child : Nat}
    (found : typedField entries index = some child)
    {layout : ConstructorLayout} {children : List (Nat × Nat)}
    (member : (layout, children) ∈ entries) (below : index < layout.objectFields) :
    (index, child) ∈ children := by
  unfold typedField at found
  split at found
  · split at found
    · next agree =>
        cases found
        have entry := List.all_eq_true.mp agree (layout, children) member
        simp only [below, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq] at entry
        obtain ⟨_, _, split, _⟩ := List.lookup_eq_some_iff.mp entry
        rw [split]
        simp
    · cases found
  · cases found

/-- An object field that an object of a layout holds lies below the object fields of the
layout. -/
theorem ConstructorLayout.Matches.index_lt {layout : ConstructorLayout}
    {object : CertiLean.Runtime.HeapObject} (matched : layout.Matches object)
    {objectFields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes) {index : Nat}
    {field : CertiLean.Runtime.Value} (found : objectFields[index]? = some field) :
    index < layout.objectFields := by
  obtain ⟨_, objectFields', _, _, payload', length, _, _⟩ := matched
  rw [payload] at payload'
  cases payload'
  exact length ▸ (List.getElem?_eq_some_iff.mp found).1

/-- `fieldShape shape index`: the shape of the object field `index` of a value of the optional
shape `shape`: the tree shape again at a recursive position of a tree shape, the constructor
shape of the layouts of `index` in the positions of a fields shape, the shape `treeAt entries none`
at a position that `recursiveAt entries tag` allows of a shape `treeAt entries tag`, the typed
shape of the type `typedField` gives the field of a shape `typed table type`, else none. -/
def fieldShape : Option ObjectShape → Nat → Option ObjectShape
  | some (.tree layouts recursive), index =>
      if index ∈ recursive then some (.tree layouts recursive) else none
  | some (.fields positions), index => (positions.lookup index).map .constructor
  | some (.treeAt entries tag), index =>
      if recursiveAt entries tag index then some (.treeAt entries none) else none
  | some (.typed table type), index => (typedField (table[type]?.getD []) index).map (.typed table)
  | _, _ => none

/-- `ShapeImplies first second`: the optional shape `first` guarantees the optional shape
`second`. No shape is required by `none`; `none` guarantees no shape. -/
def ShapeImplies : Option ObjectShape → Option ObjectShape → Bool
  | _, none => true
  | some first, some second => first.le second
  | none, some _ => false

/-- Every optional shape implies itself. -/
theorem ShapeImplies.refl (shape : Option ObjectShape) : ShapeImplies shape shape = true := by
  rcases shape with _ | (_ | layouts | ⟨layouts, recursive⟩ | positions | ⟨entries, _ | tag⟩) <;>
    simp [ShapeImplies, ObjectShape.le]

/-- `Shaped heap shape value`: `value` has the shape `shape` in `heap`, when `shape` is one. -/
def Shaped (heap : CertiLean.Runtime.Heap) (shape : Option ObjectShape)
    (value : CertiLean.Runtime.Value) : Prop :=
  ∀ required, shape = some required → required.Holds heap value

/-- Every value has the optional shape `none`, in every heap. -/
theorem Shaped.none (heap : CertiLean.Runtime.Heap) (value : CertiLean.Runtime.Value) :
    Shaped heap none value :=
  fun _ absent => nomatch absent

/-- A value that has the shape `shape` in `heap` has the optional shape `some shape` there. -/
theorem Shaped.of_holds {heap : CertiLean.Runtime.Heap} {shape : ObjectShape}
    {value : CertiLean.Runtime.Value} (holds : shape.Holds heap value) :
    Shaped heap (some shape) value := by
  rintro required ⟨⟩
  exact holds

/-- The tagged payload `0` has every optional shape. -/
theorem Shaped.tagged_zero (heap : CertiLean.Runtime.Heap) (shape : Option ObjectShape) :
    Shaped heap shape (.tagged 0) :=
  fun required _ => ObjectShape.Holds.tagged_zero heap required

/-- A value with the optional shape `first` has every optional shape `second` that `first` implies
(`ShapeImplies first second = true`). -/
theorem Shaped.implies {heap : CertiLean.Runtime.Heap} {first second : Option ObjectShape}
    {value : CertiLean.Runtime.Value} (implies : ShapeImplies first second = true)
    (shaped : Shaped heap first value) : Shaped heap second value := by
  rintro required rfl
  cases first with
  | none => simp [ShapeImplies] at implies
  | some first =>
      simp only [ShapeImplies] at implies
      exact ObjectShape.Holds.mono implies (shaped first rfl)

/-- The read of the object field `index` of a value of the optional shape `shape` has the shape
`fieldShape shape index`. -/
theorem Shaped.field {state state' : CertiLean.Runtime.State} {shape : Option ObjectShape}
    {index : Nat} {value field : CertiLean.Runtime.Value}
    (shaped : Shaped state.heap shape value)
    (projection : CertiLean.Runtime.ObjectProjection index value state state' field) :
    Shaped state.heap (fieldShape shape index) field := by
  intro required present
  cases shape with
  | none => simp [fieldShape] at present
  | some shape =>
      cases shape with
      | live => simp [fieldShape] at present
      | constructor => simp [fieldShape] at present
      | tree layouts recursive =>
          simp only [fieldShape] at present
          split at present
          · next position =>
              cases present
              cases shaped _ rfl with
              | tree _ _ _ holds => exact .tree _ _ _ (holds.field position projection)
          · cases present
      | fields positions =>
          simp only [fieldShape] at present
          cases found : positions.lookup index with
          | none => rw [found] at present; cases present
          | some fieldLayouts =>
              rw [found] at present
              cases present
              cases projection with
              | constructor lookup payload field =>
                  cases shaped _ rfl with
                  | fieldsHeap _ _ object' lookup' children =>
                      rw [lookup] at lookup'
                      cases lookup'
                      exact children payload found field
      | treeAt entries tag =>
          simp only [fieldShape] at present
          split at present
          · next allowed =>
              cases present
              cases shaped _ rfl with
              | treeAt _ _ _ holds => exact .treeAt _ _ _ (holds.field allowed projection)
          · cases present
      | typed table type =>
          simp only [fieldShape] at present
          cases found : typedField (table[type]?.getD []) index with
          | none => rw [found] at present; cases present
          | some child =>
              rw [found] at present
              cases present
              cases projection with
              | constructor lookup payload field =>
                  cases shaped _ rfl with
                  | typed _ _ _ holds =>
                      cases holds with
                      | heap _ _ object' lookup' layout children member matched fields =>
                          rw [lookup] at lookup'
                          cases lookup'
                          exact .typed _ _ _ (fields payload (typedField_mem found member
                            (matched.index_lt payload field)) field)

/-! ## Heap steps that keep shapes -/

/-- `ShapesKept heap heap'`: every value that has a shape in `heap` has it in `heap'`. -/
def ShapesKept (heap heap' : CertiLean.Runtime.Heap) : Prop :=
  ∀ ⦃shape : ObjectShape⦄ ⦃value : CertiLean.Runtime.Value⦄,
    shape.Holds heap value → shape.Holds heap' value

/-- `ShapesKept` is reflexive: every heap keeps its own shapes. -/
theorem ShapesKept.refl (heap : CertiLean.Runtime.Heap) : ShapesKept heap heap :=
  fun _ _ holds => holds

/-- `ShapesKept` is transitive: `ShapesKept first second` and `ShapesKept second third` give
`ShapesKept first third`. -/
theorem ShapesKept.trans {first second third : CertiLean.Runtime.Heap}
    (kept : ShapesKept first second) (kept' : ShapesKept second third) :
    ShapesKept first third :=
  fun _ _ holds => kept' (kept holds)

/-- A value with an optional shape in `heap` has it in every heap `heap'` that keeps the shapes of
`heap` (`ShapesKept heap heap'`). -/
theorem Shaped.kept {heap heap' : CertiLean.Runtime.Heap} {shape : Option ObjectShape}
    {value : CertiLean.Runtime.Value} (kept : ShapesKept heap heap')
    (shaped : Shaped heap shape value) : Shaped heap' shape value :=
  fun required present => kept (shaped required present)

/-- A heap that keeps every object of `heap` at its address keeps the shapes. -/
theorem ShapesKept.of_lookup {heap heap' : CertiLean.Runtime.Heap}
    (lookup : ∀ address object, heap address = some object → heap' address = some object) :
    ShapesKept heap heap' := by
  intro shape value holds
  induction holds with
  | liveTagged payload fits => exact .liveTagged payload fits
  | liveHeap address object found => exact .liveHeap address object (lookup _ _ found)
  | constructorTagged layouts payload fits => exact .constructorTagged layouts payload fits
  | constructorHeap layouts address object found layout member matched =>
      exact .constructorHeap layouts address object (lookup _ _ found) layout member matched
  | tree layouts recursive value holds =>
      exact .tree layouts recursive value (holds.of_lookup lookup)
  | fieldsTagged positions payload fits => exact .fieldsTagged positions payload fits
  | fieldsHeap positions address object found _ children =>
      exact .fieldsHeap positions address object (lookup _ _ found)
        fun _ _ _ payload _ _ _ position field => children payload position field
  | treeAt entries tag value holds => exact .treeAt entries tag value (holds.of_lookup lookup)
  | typed table type value holds => exact .typed table type value (holds.of_lookup lookup)

/-- Inserting an object at an address without one keeps the shapes. -/
theorem ShapesKept.insert_fresh {heap : CertiLean.Runtime.Heap}
    {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    (fresh : heap address = none) : ShapesKept heap (heap.insert address object) := by
  refine ShapesKept.of_lookup fun candidate found lookup => ?_
  have different : candidate ≠ address := by
    rintro rfl
    rw [fresh] at lookup
    cases lookup
  exact (CertiLean.Runtime.Heap.insert_other _ _ _ _ different).trans lookup

/-- Replacing an object by one with the same object fields that matches every constructor layout
the old one matches keeps the shapes. -/
theorem ShapesKept.insert_replace {heap : CertiLean.Runtime.Heap}
    {address : CertiLean.Runtime.Address} {object object' : CertiLean.Runtime.HeapObject}
    (lookup : heap address = some object)
    (layouts : ∀ layout : ConstructorLayout, layout.Matches object → layout.Matches object')
    (fields : ∀ objectFields usizeFields scalarBytes,
      object'.payload = .constructor objectFields usizeFields scalarBytes →
        ∃ usizeFields' scalarBytes',
          object.payload = .constructor objectFields usizeFields' scalarBytes') :
    ShapesKept heap (heap.insert address object') := by
  intro shape value holds
  induction holds with
  | liveTagged payload fits => exact .liveTagged payload fits
  | liveHeap candidate found found_lookup =>
      by_cases same : candidate = address
      · subst same
        exact .liveHeap _ object' (CertiLean.Runtime.Heap.insert_self _ _ _)
      · exact .liveHeap _ found
          ((CertiLean.Runtime.Heap.insert_other _ _ _ _ same).trans found_lookup)
  | constructorTagged shapeLayouts payload fits => exact .constructorTagged shapeLayouts payload fits
  | constructorHeap shapeLayouts candidate found found_lookup layout member matched =>
      by_cases same : candidate = address
      · subst same
        rw [lookup] at found_lookup
        cases found_lookup
        exact .constructorHeap shapeLayouts _ object' (CertiLean.Runtime.Heap.insert_self _ _ _)
          layout member (layouts layout matched)
      · exact .constructorHeap shapeLayouts _ found
          ((CertiLean.Runtime.Heap.insert_other _ _ _ _ same).trans found_lookup)
          layout member matched
  | tree shapeLayouts recursive value holds =>
      exact .tree shapeLayouts recursive value (holds.insert_replace lookup layouts fields)
  | fieldsTagged positions payload fits => exact .fieldsTagged positions payload fits
  | fieldsHeap positions candidate found found_lookup _ children =>
      by_cases same : candidate = address
      · subst same
        rw [lookup] at found_lookup
        cases found_lookup
        exact .fieldsHeap positions _ object' (CertiLean.Runtime.Heap.insert_self _ _ _)
          fun objectFields usizeFields scalarBytes payload _ _ _ position field => by
            obtain ⟨usizeFields', scalarBytes', payload'⟩ :=
              fields objectFields usizeFields scalarBytes payload
            exact children payload' position field
      · exact .fieldsHeap positions _ found
          ((CertiLean.Runtime.Heap.insert_other _ _ _ _ same).trans found_lookup)
          fun _ _ _ payload _ _ _ position field => children payload position field
  | treeAt entries tag value holds =>
      exact .treeAt entries tag value (holds.insert_replace lookup layouts fields)
  | typed table type value holds =>
      exact .typed table type value (holds.insert_replace lookup layouts fields)

/-- An object with the same header tag as `object` and, if `object` has a constructor payload, a
constructor payload with the same field counts, matches every layout `object` matches. -/
theorem ConstructorLayout.Matches.transfer {layout : ConstructorLayout}
    {object object' : CertiLean.Runtime.HeapObject} (matched : layout.Matches object)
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
structure ShapeStep (state state' : CertiLean.Runtime.State) : Prop where
  /-- Every value with a shape in the heap of `state` has it in the heap of `state'`. -/
  kept : ShapesKept state.heap state'.heap
  /-- Objects below `next` stay below `next`. -/
  belowNext : state.HeapBelowNext → state'.HeapBelowNext
  /-- Every local reads the same value. -/
  read_eq : ∀ localId, state'.read localId = state.read localId

/-- `ShapeStep` is reflexive: staying in `state` is a shape step. -/
theorem ShapeStep.refl (state : CertiLean.Runtime.State) : ShapeStep state state :=
  ⟨ShapesKept.refl _, id, fun _ => rfl⟩

/-- Allocation is a shape step from a state whose objects lie below `next`. -/
theorem ShapeStep.allocate {state : CertiLean.Runtime.State}
    (below : state.HeapBelowNext) (object : CertiLean.Runtime.HeapObject) :
    ShapeStep state (state.allocate object).1 := by
  refine ⟨ShapesKept.insert_fresh (address := state.next) ?_,
    fun _ => state.allocate_heapBelowNext object below, fun _ => rfl⟩
  cases fresh : state.heap state.next with
  | none => rfl
  | some found => exact absurd (below _ found fresh) (Nat.lt_irrefl _)

/-- Replacing an object of the heap by one with the same object fields that matches every
constructor layout the old one matches is a shape step. -/
theorem ShapeStep.replaceObject {state : CertiLean.Runtime.State}
    {address : CertiLean.Runtime.Address} {object object' : CertiLean.Runtime.HeapObject}
    (lookup : state.heap address = some object)
    (layouts : ∀ layout : ConstructorLayout, layout.Matches object → layout.Matches object')
    (fields : ∀ objectFields usizeFields scalarBytes,
      object'.payload = .constructor objectFields usizeFields scalarBytes →
        ∃ usizeFields' scalarBytes',
          object.payload = .constructor objectFields usizeFields' scalarBytes') :
    ShapeStep state (state.replaceObject address object') := by
  refine ⟨ShapesKept.insert_replace lookup layouts fields, fun below => ?_, fun _ => rfl⟩
  intro candidate found found_lookup
  by_cases same : candidate = address
  · subst same
    exact below _ object lookup
  · exact below candidate found
      ((CertiLean.Runtime.Heap.insert_other _ _ _ _ same).symm.trans found_lookup)

/-- Heap growth (`Source.Model.Grow`) that keeps the local reads and the objects below `next`
is a shape step. -/
theorem ShapeStep.of_grow {state state' : CertiLean.Runtime.State}
    (grow : CertiLean.Source.Model.Grow state state') (below : state'.HeapBelowNext)
    (read_eq : ∀ localId, state'.read localId = state.read localId) :
    ShapeStep state state' :=
  ⟨ShapesKept.of_lookup grow.2, fun _ => below, read_eq⟩

/-- Writing an object field of a constructor payload. -/
theorem withObjectField_of_payload {object : CertiLean.Runtime.HeapObject}
    {objectFields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (index : Nat) (value : CertiLean.Runtime.Value) :
    object.withObjectField index value =
      { object with
        payload := .constructor (objectFields.set index value) usizeFields scalarBytes } := by
  unfold CertiLean.Runtime.HeapObject.withObjectField
  rw [payload]

/-- Writing a machine-word scalar field of a constructor payload. -/
theorem withUSizeField_of_payload {object : CertiLean.Runtime.HeapObject}
    {objectFields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (index : Nat) (value : UInt64) :
    object.withUSizeField index value =
      { object with
        payload := .constructor objectFields (usizeFields.set index value) scalarBytes } := by
  unfold CertiLean.Runtime.HeapObject.withUSizeField
  rw [payload]

/-- Writing scalar bytes of a constructor payload. -/
theorem withScalarBytes_of_payload {object : CertiLean.Runtime.HeapObject}
    {objectFields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (offset : Nat) (bytes : List UInt8) :
    object.withScalarBytes offset bytes =
      { object with
        payload := .constructor objectFields usizeFields
          (CertiLean.Runtime.replaceRange scalarBytes offset bytes) } := by
  unfold CertiLean.Runtime.HeapObject.withScalarBytes
  rw [payload]

/-- An object whose constructor payload is replaced by one with the same field counts matched
every layout the old object matches. -/
theorem ConstructorLayout.Matches.of_payload {layout : ConstructorLayout}
    {object : CertiLean.Runtime.HeapObject} {objectFields objectFields' : List CertiLean.Runtime.Value}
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

/-- Writing a machine-word scalar field of a constructor object (`USizeSet`) is a shape step: it
replaces the object by one with the same tag and field counts. -/
theorem ShapeStep.usizeSet {object value : CertiLean.Runtime.Value} {index : Nat}
    {state state' : CertiLean.Runtime.State}
    (set : CertiLean.Runtime.USizeSet object index value state state') :
    ShapeStep state state' := by
  cases set with
  | constructor lookup payload _ _ =>
      refine ShapeStep.replaceObject lookup (fun _ matched => ?_) fun _ _ _ found => ?_
      · rw [withUSizeField_of_payload payload]
        exact matched.of_payload payload rfl List.length_set rfl
      · rw [withUSizeField_of_payload payload] at found
        cases found
        exact ⟨_, _, payload⟩

/-- Writing a scalar into the byte region of a constructor object (`ScalarSet`) is a shape step: it
replaces the object by one with the same tag and field counts. -/
theorem ShapeStep.scalarSet {byteOrder : CertiLean.Runtime.ByteOrder}
    {object value : CertiLean.Runtime.Value} {index offset : Nat} {type : Expr}
    {state state' : CertiLean.Runtime.State}
    (set : CertiLean.Runtime.ScalarSet byteOrder object index offset value type state state') :
    ShapeStep state state' := by
  cases set with
  | constructor lookup payload _ _ _ bound =>
      refine ShapeStep.replaceObject lookup (fun _ matched => ?_) fun _ _ _ found => ?_
      · rw [withScalarBytes_of_payload payload]
        exact matched.of_payload payload rfl rfl
          (CertiLean.Runtime.List.length_replaceRange _ _ _ bound)
      · rw [withScalarBytes_of_payload payload] at found
        cases found
        exact ⟨_, _, payload⟩

/-- An increment (`Increment`) is a shape step: it keeps the state or replaces only the reference
count of one object. -/
theorem ShapeStep.increment {value : CertiLean.Runtime.Value} {count : Nat}
    {check persistent : Bool} {state state' : CertiLean.Runtime.State}
    (increment : CertiLean.Runtime.Increment value count check persistent state state') :
    ShapeStep state state' := by
  cases increment with
  | persistent => exact ShapeStep.refl _
  | taggedChecked => exact ShapeStep.refl _
  | heap lookup =>
      exact ShapeStep.replaceObject lookup (fun _ matched => matched.transfer rfl
        fun objectFields usizeFields scalarBytes found =>
          ⟨objectFields, usizeFields, scalarBytes, found, rfl, rfl, rfl⟩)
        fun _ usizeFields scalarBytes found => ⟨usizeFields, scalarBytes, found⟩

/-- A non-final decrement (`DecrementNonfinal`) is a shape step: it keeps the state or replaces
only the count of one object. -/
theorem ShapeStep.decrementNonfinal {value : CertiLean.Runtime.Value}
    {check persistent : Bool} {knownObjects : Option Nat}
    {state state' : CertiLean.Runtime.State}
    (decrement :
      CertiLean.Runtime.DecrementNonfinal value check persistent knownObjects state state') :
    ShapeStep state state' := by
  cases decrement with
  | persistent => exact ShapeStep.refl _
  | taggedChecked => exact ShapeStep.refl _
  | heap lookup _ =>
      exact ShapeStep.replaceObject lookup (fun _ matched => matched.transfer rfl
        fun objectFields usizeFields scalarBytes found =>
          ⟨objectFields, usizeFields, scalarBytes, found, rfl, rfl, rfl⟩)
        fun _ usizeFields scalarBytes found => ⟨usizeFields, scalarBytes, found⟩

/-! ## The invariant -/

/-- A shape witness: the shape each local of a body is claimed to have (`none`: no claim). -/
abbrev ShapeContext := FVarId → Option ObjectShape

/-- `LocalsShaped shapes heap state`: every local of `state` holds a value of the shape `shapes`
claims for it, in `heap`. -/
def LocalsShaped (shapes : ShapeContext) (heap : CertiLean.Runtime.Heap)
    (state : CertiLean.Runtime.State) : Prop :=
  ∀ ⦃localId : FVarId⦄ ⦃value : CertiLean.Runtime.Value⦄,
    state.read localId = some value → Shaped heap (shapes localId) value

/-- Writing a value of the claimed shape keeps the locals shaped. -/
theorem LocalsShaped.write {shapes : ShapeContext} {heap : CertiLean.Runtime.Heap}
    {state : CertiLean.Runtime.State} {written : FVarId} {value : CertiLean.Runtime.Value}
    (locals : LocalsShaped shapes heap state) (shaped : Shaped heap (shapes written) value) :
    LocalsShaped shapes heap (state.write written value) := by
  intro localId found read
  rw [Runtime.State.read_write] at read
  split at read
  · rename_i same
    cases read
    cases CertiLean.EmitC.SemanticBridge.fvarId_eq_of_name_eq same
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
structure HeapInvariant (shapes : ShapeContext) (state : CertiLean.Runtime.State) : Prop where
  /-- Every object lies below `next`. -/
  heapBelowNext : state.HeapBelowNext
  /-- Every local holds a value of its claimed shape. -/
  localsShaped : LocalsShaped shapes state.heap state

/-- A shape step from a state with the invariant under `shapes` reaches a state with the invariant
under `shapes`. -/
theorem HeapInvariant.step {shapes : ShapeContext} {state state' : CertiLean.Runtime.State}
    (invariant : HeapInvariant shapes state) (step : ShapeStep state state') :
    HeapInvariant shapes state' :=
  ⟨step.belowNext invariant.heapBelowNext, fun localId _ read =>
    (invariant.localsShaped ((step.read_eq localId).symm.trans read)).kept step.kept⟩

/-- Writing to `written` a value that has, in the heap of `state`, the shape claimed for `written`
keeps the invariant. -/
theorem HeapInvariant.write {shapes : ShapeContext} {state : CertiLean.Runtime.State}
    {written : FVarId} {value : CertiLean.Runtime.Value}
    (invariant : HeapInvariant shapes state)
    (shaped : Shaped state.heap (shapes written) value) :
    HeapInvariant shapes (state.write written value) :=
  ⟨invariant.heapBelowNext, invariant.localsShaped.write shaped⟩

/-- A value with a constructor shape satisfies `ObjectTagDiscriminant`: it is a tagged payload
below `UInt32.size` or the address of an object of the heap with a constructor payload. -/
theorem ObjectShape.Holds.objectTagDiscriminant {state : CertiLean.Runtime.State}
    {layouts : List ConstructorLayout} {value : CertiLean.Runtime.Value}
    (holds : (ObjectShape.constructor layouts).Holds state.heap value) :
    CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant state value := by
  cases holds with
  | constructorTagged _ payload fits => exact .tagged payload fits
  | constructorHeap _ address object lookup _ _ matched =>
      obtain ⟨_, objectFields, usizeFields, scalarBytes, payload, _⟩ := matched
      exact .heap address object lookup objectFields usizeFields scalarBytes payload

/-- **The discriminant of an object `cases`.** A local whose claimed shape implies a constructor
shape (of any layouts; a constructor or a tree shape) holds, in every state with the invariant, a
value that satisfies `ObjectTagDiscriminant`: a tagged payload below `UInt32.size` or the address
of an object of the heap with a constructor payload. -/
theorem HeapInvariant.objectTagDiscriminant {shapes : ShapeContext}
    {state : CertiLean.Runtime.State} {discriminant : FVarId}
    {layouts : List ConstructorLayout} {value : CertiLean.Runtime.Value}
    (invariant : HeapInvariant shapes state)
    (shape : ShapeImplies (shapes discriminant) (some (.constructor layouts)) = true)
    (read : state.read discriminant = some value) :
    CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant state value :=
  (Shaped.implies shape (invariant.localsShaped read) _ rfl).objectTagDiscriminant

/-- **The premise `discriminantShape` of `ObjectTagCalleeRuns.of_shape`** (`Body/ObjTagCallee.lean`,
the tag callee run that the framed object `cases` steps of `Body/ObjTag.lean` take), in the form it
quantifies it, over the states with the invariant instead of all typed states: when the shape the
witness claims for `discriminant` implies a constructor shape, every state with the invariant that
reads a value from `discriminant` satisfies `ObjectTagDiscriminant` for it. -/
theorem HeapInvariant.discriminantShape {shapes : ShapeContext} {discriminant : FVarId}
    {layouts : List ConstructorLayout}
    (shape : ShapeImplies (shapes discriminant) (some (.constructor layouts)) = true) :
    ∀ (sourceState : CertiLean.Runtime.State) (value : CertiLean.Runtime.Value),
      HeapInvariant shapes sourceState → sourceState.read discriminant = some value →
        CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant
          sourceState value :=
  fun _ _ invariant read => invariant.objectTagDiscriminant shape read

/-- `narrowAt shapes discriminant tag`: the witness `shapes` with the tag `tag` known for
`discriminant` when `shapes` claims a `treeAt` shape for it (the witness of the alternative of
tag `tag` of a `cases` on `discriminant`); every other claim is that of `shapes`. -/
def narrowAt (shapes : ShapeContext) (discriminant : FVarId) (tag : Nat) : ShapeContext :=
  fun localId =>
    match localId == discriminant, shapes localId with
    | true, some (.treeAt entries _) => some (.treeAt entries (some tag))
    | _, shape => shape

/-- `altShapes shapes discriminant alternative`: the witness under which the checker reads the
code of `alternative` of a `cases` on `discriminant`: `narrowAt` with the tag `info.cidx` for a
constructor alternative `ctorAlt info`, `shapes` for any other one. -/
def altShapes (shapes : ShapeContext) (discriminant : FVarId) : Alt .impure → ShapeContext
  | .ctorAlt info _ _ => narrowAt shapes discriminant info.cidx
  | _ => shapes

/-- The invariant under `shapes` in a state where the discriminant `discriminant` reads a value
whose tag read (`Value.caseTag?`) is `tag` is the invariant under `narrowAt shapes discriminant
tag`. -/
theorem HeapInvariant.narrowed {shapes : ShapeContext} {state : CertiLean.Runtime.State}
    {discriminant : FVarId} {value : CertiLean.Runtime.Value} {tag : Nat}
    (invariant : HeapInvariant shapes state) (read : state.read discriminant = some value)
    (tagRead : value.caseTag? state = some tag) :
    HeapInvariant (narrowAt shapes discriminant tag) state := by
  refine ⟨invariant.heapBelowNext, fun localId localValue readLocal => ?_⟩
  have shaped := invariant.localsShaped readLocal
  dsimp only [narrowAt]
  split
  · next entries _ same claimed =>
      cases LawfulBEq.eq_of_beq same
      rw [read] at readLocal
      cases readLocal
      cases shaped _ claimed with
      | treeAt _ _ _ holds => exact Shaped.of_holds (.treeAt _ _ _ (holds.narrow tagRead))
  · exact shaped

/-- **The alternative a `cases` selects keeps the invariant.** In a state with the invariant under
`shapes` where the discriminant reads a value whose tag read is `tag`, the code that `selectAlt?`
selects for `tag` is the code of an alternative `alternative` of the list, and the state has the
invariant under its witness `altShapes shapes discriminant alternative`. -/
theorem HeapInvariant.selected {shapes : ShapeContext} {state : CertiLean.Runtime.State}
    {discriminant : FVarId} {value : CertiLean.Runtime.Value} {tag : Nat}
    {alternatives : List (Alt .impure)} {body : Code .impure}
    (invariant : HeapInvariant shapes state) (read : state.read discriminant = some value)
    (tagRead : value.caseTag? state = some tag)
    (selection : selectAlt? tag alternatives = some body) :
    ∃ alternative ∈ alternatives, alternative.getCode = body ∧
      HeapInvariant (altShapes shapes discriminant alternative) state := by
  obtain ⟨alternative, member, code, tagged⟩ :=
    CertiLean.Source.Ownership.Invariant.selectAlt?_alt selection
  refine ⟨alternative, member, code, ?_⟩
  cases alternative with
  | ctorAlt info code' _ =>
      rw [← tagged info code' rfl] at tagRead
      exact invariant.narrowed read tagRead
  | alt => exact invariant
  | default => exact invariant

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
def ParametersShaped (context : ShapeContext) (heap : CertiLean.Runtime.Heap) :
    List (Param .impure) → List CertiLean.Runtime.Value → Prop
  | parameter :: parameters, argument :: arguments =>
      Shaped heap (context parameter.fvarId) argument ∧
        ParametersShaped context heap parameters arguments
  | _, _ => True

/-- The argument values `arguments` of a call of `name` have the parameter shapes of every
declaration of `P` named `name`; the carried companion of `ModuleArgumentsTyped`. -/
def ArgumentsShaped (P : List (Decl .impure)) (signature : ShapeSignature) (name : Name)
    (heap : CertiLean.Runtime.Heap) (arguments : List CertiLean.Runtime.Value) : Prop :=
  ∀ d ∈ P, d.name = name → ParametersShaped (signature.locals name) heap d.params.toList arguments

/-- `CallsShaped P signature calls`: every call of `calls` from a state whose objects lie below
`next`, on arguments with the parameter shapes of the called declarations, is a `ShapeStep` and
returns a value of the result shape of the called name. -/
def CallsShaped (P : List (Decl .impure)) (signature : ShapeSignature)
    (calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ name arguments state state' result, calls name arguments state state' result →
    ArgumentsShaped P signature name state.heap arguments → state.HeapBelowNext →
      ShapeStep state state' ∧ Shaped state'.heap (signature.result name) result

/-- A call relation contained in one with shaped calls has shaped calls. -/
theorem CallsShaped.mono {P : List (Decl .impure)} {signature : ShapeSignature}
    {calls calls' : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (contained : ∀ name arguments state state' result,
      calls name arguments state state' result → calls' name arguments state state' result)
    (shaped : CallsShaped P signature calls') : CallsShaped P signature calls :=
  fun name arguments state state' result call =>
    shaped name arguments state state' result (contained _ _ _ _ _ call)

/-- The modeled externs of the top half (`CertiLean.Source.Model.Prim`) have shaped calls when the
signature claims no result shape for them. -/
theorem CallsShaped.prim {P : List (Decl .impure)} {signature : ShapeSignature}
    (results : ∀ name, name ∈ CertiLean.Source.primNames → signature.result name = none) :
    CallsShaped P signature CertiLean.Source.Model.Prim := by
  intro name arguments state state' result call _ below
  obtain ⟨step, below', read_eq⟩ := CertiLean.Source.Model.Prim.frame below call
  refine ⟨step.elim (fun grow => ShapeStep.of_grow grow below' read_eq) fun step =>
    step.elim ShapeStep.increment fun ⟨_, _, _, increment, drop, grow⟩ =>
      ⟨((ShapeStep.increment increment).kept.trans (ShapeStep.decrementNonfinal drop).kept).trans
        (ShapesKept.of_lookup grow.2), fun _ => below', read_eq⟩, ?_⟩
  rw [results name (CertiLean.Source.Model.Prim.mem_primNames call)]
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
  | .oproj index object .. => ShapeImplies (fieldShape (shapes object) index) (shapes destination)
  | .uproj .. | .sproj .. | .unbox .. | .isShared .. => (shapes destination).isNone
  | .fap name arguments .. =>
      callArgumentsFit P signature shapes name arguments.toList &&
        ShapeImplies (signature.result name) (shapes destination)
  | .fvar .. | .pap .. | .reset .. | .reuse .. | .proj .. | .const .. => false

mutual
/-- The checker of a body under the witness `shapes` with result shape `result`: every `let` is
checked by `letShapeOk`, every returned local has a claim that implies `result`, and the field
updates `uset`, `sset` and the increments are allowed (they keep the tag, the field counts and the
object fields of every object). The object field update `oset` (which could write a value that is
not a tree value at a recursive position), join points, `setTag`, `dec` and `del` are not
covered. The code of a constructor alternative `ctorAlt info` of a `cases` on `discriminant` is
checked under `narrowAt shapes discriminant info.cidx` (its tag is known there). -/
def codeShapeOk (P : List (Decl .impure)) (signature : ShapeSignature) (shapes : ShapeContext)
    (result : Option ObjectShape) : Code .impure → Bool
  | .let declaration next =>
      letShapeOk P signature shapes declaration.fvarId declaration.value &&
        codeShapeOk P signature shapes result next
  | .cases ⟨_, _, discriminant, alternatives⟩ =>
      altsShapeOk P signature shapes discriminant result alternatives
  | .return localId => ShapeImplies (shapes localId) result
  | .unreach .. => true
  | .uset _ _ _ next _ | .sset _ _ _ _ _ next _
  | .inc _ _ _ _ next _ => codeShapeOk P signature shapes result next
  | .oset .. | .jp .. | .jmp .. | .fun .. | .setTag .. | .dec .. | .del .. => false
  termination_by structural code => code

/-- Every alternative of a `cases` on `discriminant` is checked. -/
def altsShapeOk (P : List (Decl .impure)) (signature : ShapeSignature) (shapes : ShapeContext)
    (discriminant : FVarId) (result : Option ObjectShape) : Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => altListShapeOk P signature shapes discriminant result alternatives
  termination_by structural alternatives => alternatives

/-- Every alternative of the list of a `cases` on `discriminant` is checked. -/
def altListShapeOk (P : List (Decl .impure)) (signature : ShapeSignature)
    (shapes : ShapeContext) (discriminant : FVarId) (result : Option ObjectShape) :
    List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      altShapeOk P signature shapes discriminant result alternative &&
        altListShapeOk P signature shapes discriminant result alternatives
  termination_by structural alternatives => alternatives

/-- The code of an alternative of a `cases` on `discriminant` is checked, a constructor
alternative `ctorAlt info` under `narrowAt shapes discriminant info.cidx`. -/
def altShapeOk (P : List (Decl .impure)) (signature : ShapeSignature) (shapes : ShapeContext)
    (discriminant : FVarId) (result : Option ObjectShape) : Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt info code _ =>
      codeShapeOk P signature (narrowAt shapes discriminant info.cidx) result code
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

/-- If `altListShapeOk` accepts a list of alternatives of a `cases` on `discriminant`,
`codeShapeOk` accepts the code of each of them under its witness (`altShapes`) and the same result
shape. -/
theorem altListShapeOk_mem {P : List (Decl .impure)} {signature : ShapeSignature}
    {shapes : ShapeContext} {discriminant : FVarId} {result : Option ObjectShape} :
    ∀ {alternatives : List (Alt .impure)},
      altListShapeOk P signature shapes discriminant result alternatives = true →
        ∀ alternative ∈ alternatives,
          codeShapeOk P signature (altShapes shapes discriminant alternative) result
            alternative.getCode = true
  | [], _, _, member => nomatch member
  | head :: tail, checked, alternative, member => by
      simp only [altListShapeOk, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · cases alternative with
        | alt _ _ _ impure => cases impure
        | ctorAlt _ code _ => simpa only [altShapeOk, altShapes, Alt.getCode] using checked.1
        | default code => simpa only [altShapeOk, altShapes, Alt.getCode] using checked.1
      · exact altListShapeOk_mem checked.2 alternative member

/-- If `codeShapeOk` accepts a `cases`, it accepts the code of each of its alternatives under its
witness (`altShapes` of the discriminant) and the same result shape. -/
theorem codeShapeOk_cases {P : List (Decl .impure)} {signature : ShapeSignature}
    {shapes : ShapeContext} {result : Option ObjectShape} {casesValue : Cases .impure}
    (checked : codeShapeOk P signature shapes result (.cases casesValue) = true) :
    ∀ alternative ∈ casesValue.alts.toList,
      codeShapeOk P signature (altShapes shapes casesValue.discr alternative) result
        alternative.getCode = true := by
  obtain ⟨_, _, _, ⟨alternatives⟩⟩ := casesValue
  simp only [codeShapeOk, altsShapeOk] at checked
  exact altListShapeOk_mem checked

/-! ## Soundness of the checker -/

/-- In a state with the invariant under `shapes`, if the arguments fit the parameter shapes of
`context` (`argumentsFit`), their values (`EvalArgs`) satisfy `ParametersShaped context` in the heap
of the state. -/
theorem argumentsFit_sound {primitives : CertiLean.Runtime.Primitives}
    {shapes context : ShapeContext} {state : CertiLean.Runtime.State}
    (invariant : HeapInvariant shapes state) :
    ∀ {parameters : List (Param .impure)} {arguments : List (Arg .impure)}
      {values : List (CertiLean.Runtime.model primitives).Value},
      argumentsFit shapes context parameters arguments = true →
      EvalArgs (CertiLean.Runtime.model primitives) state arguments values →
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
theorem callArgumentsFit_sound {primitives : CertiLean.Runtime.Primitives}
    {P : List (Decl .impure)} {signature : ShapeSignature} {shapes : ShapeContext}
    {state : CertiLean.Runtime.State} {name : Name} {arguments : List (Arg .impure)}
    {values : List CertiLean.Runtime.Value}
    (invariant : HeapInvariant shapes state)
    (fit : callArgumentsFit P signature shapes name arguments = true)
    (evaluation : EvalArgs (CertiLean.Runtime.model primitives) state arguments values) :
    ArgumentsShaped P signature name state.heap values := by
  intro d member named
  have := List.all_eq_true.mp fit d member
  simp only [named, bne_self_eq_false, Bool.false_or] at this
  exact argumentsFit_sound invariant this evaluation

/-- The literal relation of the 64-bit runtime is a shape step from a state whose objects lie
below `next`, and its result has the shape of the literal. -/
theorem literalEvaluation_shaped {literal : LitValue} {state state' : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (evaluation : CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64 literal state state'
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
      · exact .liveHeap _ _ (CertiLean.Runtime.State.allocate_lookup _ _)
  | string =>
      exact ⟨ShapeStep.allocate below _,
        Shaped.of_holds (.liveHeap _ _ (CertiLean.Runtime.State.allocate_lookup _ _))⟩
  | uint8 | uint16 | uint32 | uint64 | usize => exact ⟨ShapeStep.refl _, Shaped.none _ _⟩

/-- The boxing relation is a shape step from a state whose objects lie below `next`, and its
result is a live object. -/
theorem boxEvaluation_shaped {byteOrder : CertiLean.Runtime.ByteOrder} {type : Expr}
    {input value : CertiLean.Runtime.Value} {state state' : CertiLean.Runtime.State}
    (evaluation : CertiLean.Runtime.BoxEvaluation byteOrder type input state state' value)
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
        Shaped.of_holds (.liveHeap _ _ (CertiLean.Runtime.State.allocate_lookup _ _))⟩

/-- Constructor allocation is a shape step from a state whose objects lie below `next`, and, on as
many values as the constructor has object fields, its result has the constructor shape of the
constructor's layout: an object of that layout, or, for a constructor with no runtime field, the
boxed scalar of its index when that index is below `UInt32.size`. -/
theorem constructorAllocation_shaped {info : CtorInfo} {values : List CertiLean.Runtime.Value}
    {state state' : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (allocation : CertiLean.Runtime.ConstructorAllocation info values state state' value)
    (below : state.HeapBelowNext) :
    ShapeStep state state' ∧
      (values.length = info.size → (info.isScalar = false ∨ info.cidx < UInt32.size) →
        Shaped state'.heap (some (.constructor [.ofInfo info])) value) := by
  unfold CertiLean.Runtime.ConstructorAllocation at allocation
  split at allocation
  next scalar =>
    obtain ⟨rfl, rfl⟩ := allocation
    refine ⟨ShapeStep.refl _, fun _ fits => Shaped.of_holds (.constructorTagged _ _ ?_)⟩
    rcases fits with reference | fits
    · rw [scalar] at reference
      cases reference
    · exact fits
  have stateEq : state' =
      (state.allocate (CertiLean.Runtime.HeapObject.initialConstructor info values)).1 :=
    (congrArg Prod.fst allocation).symm
  have valueEq : value =
      (state.allocate (CertiLean.Runtime.HeapObject.initialConstructor info values)).2 :=
    (congrArg Prod.snd allocation).symm
  subst stateEq valueEq
  refine ⟨ShapeStep.allocate below _, fun count _ => Shaped.of_holds
    (.constructorHeap _ _ _ (CertiLean.Runtime.State.allocate_lookup _ _) _
      (List.mem_singleton_self _) ⟨rfl, _, _, _, rfl, count, ?_, ?_⟩)⟩
  · exact List.length_replicate
  · exact List.length_replicate

/-- One `let` step of a value accepted by `letShapeOk` from a state with the invariant: the step
is a `ShapeStep`, and its value has the shape claimed for the destination. The literal and boxing
primitives are the concrete relations, and the calls are shaped. -/
theorem letStep_shaped {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : CertiLean.Runtime.Primitives} {shapes : ShapeContext}
    {state state' : (CertiLean.Runtime.model primitives).State} {type : Expr}
    {destination : FVarId} {letValue : LetValue .impure}
    {value : (CertiLean.Runtime.model primitives).Value}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    (ready : letShapeOk P signature shapes destination letValue = true)
    (invariant : HeapInvariant shapes state)
    (evaluation : EvalLet (CertiLean.Runtime.model primitives) state type letValue state' value) :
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
  | objectProjection read projection =>
      cases CertiLean.Runtime.ObjectProjection.preservesState projection
      simp only [letShapeOk] at ready
      exact ⟨ShapeStep.refl _,
        Shaped.implies ready (Shaped.field (invariant.localsShaped read) projection)⟩
  | usizeProjection _ projection =>
      cases CertiLean.Runtime.USizeProjection.preservesState projection
      exact ⟨ShapeStep.refl _, unclaimed (by simpa [letShapeOk] using ready) _⟩
  | scalarProjection _ projection =>
      cases CertiLean.Runtime.ScalarProjection.preservesState projection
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
      cases CertiLean.Runtime.IsShared.preservesState shared
      exact ⟨ShapeStep.refl _, unclaimed (by simpa [letShapeOk] using ready) _⟩

/-- **A `let` step keeps the invariant.** From a state with the invariant, a `let` of a value
accepted by `letShapeOk` steps to a state whose write of the destination has the invariant. -/
theorem HeapInvariant.evalLet {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : CertiLean.Runtime.Primitives} {shapes : ShapeContext}
    {state state' : CertiLean.Runtime.State} {declaration : LetDecl .impure}
    {value : CertiLean.Runtime.Value}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    (ready : letShapeOk P signature shapes declaration.fvarId declaration.value = true)
    (invariant : HeapInvariant shapes state)
    (evaluation : EvalLet (CertiLean.Runtime.model primitives) state declaration.type
      declaration.value state' value) :
    HeapInvariant shapes (state'.write declaration.fvarId value) := by
  obtain ⟨step, shaped⟩ := letStep_shaped literal boxing calls ready invariant evaluation
  exact (invariant.step step).write shaped

/-- The result of a run from `state` keeps the shapes of the heap of `state`, ends with its
objects below `next` and returns a value of the shape `result`; an unreachable result imposes
nothing. -/
def ReturnShaped {primitives : CertiLean.Runtime.Primitives} (result : Option ObjectShape)
    (state : CertiLean.Runtime.State) :
    ExecResult (CertiLean.Runtime.model primitives) → Prop
  | .returned value state' =>
      ShapesKept state.heap state'.heap ∧ state'.HeapBelowNext ∧ Shaped state'.heap result value
  | .unreachable _ => True

/-- If the heap of `state'` keeps the shapes of the heap of `state` (`ShapesKept`), an outcome that
is `ReturnShaped` from `state'` is `ReturnShaped` from `state`. -/
theorem ReturnShaped.prepend {primitives : CertiLean.Runtime.Primitives}
    {result : Option ObjectShape} {state state' : CertiLean.Runtime.State}
    {outcome : ExecResult (CertiLean.Runtime.model primitives)}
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
    {primitives : CertiLean.Runtime.Primitives} {shapes : ShapeContext}
    {result : Option ObjectShape}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    {joins : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure}
    {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (execution : Exec (CertiLean.Runtime.model primitives) joins state code outcome) :
    codeShapeOk P signature shapes result code = true → HeapInvariant shapes state →
      ReturnShaped result state outcome := by
  induction execution generalizing shapes with
  | letStep evaluation _ next =>
      intro ready invariant
      simp only [codeShapeOk, Bool.and_eq_true] at ready
      obtain ⟨step, shaped⟩ := letStep_shaped literal boxing calls ready.1 invariant evaluation
      exact ReturnShaped.prepend step.kept (next ready.2 ((invariant.step step).write shaped))
  | joinPoint => intro ready; simp [codeShapeOk] at ready
  | jump => intro ready; simp [codeShapeOk] at ready
  | cases discriminant tag selection _ body =>
      intro ready invariant
      obtain ⟨alternative, member, rfl, selected⟩ :=
        invariant.selected discriminant (Runtime.Value.caseTag?_of_readTag? tag) selection
      exact body (codeShapeOk_cases ready alternative member) selected
  | «return» read =>
      intro ready invariant
      simp only [codeShapeOk] at ready
      exact ⟨ShapesKept.refl _, invariant.heapBelowNext,
        Shaped.implies ready (invariant.localsShaped read)⟩
  | unreachable => intro _ _; trivial
  | objectSet => intro ready; simp [codeShapeOk] at ready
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
theorem bindParams_shaped {primitives : CertiLean.Runtime.Primitives}
    {context : ShapeContext} :
    ∀ {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
      {state entryState : CertiLean.Runtime.State},
      bindParams (CertiLean.Runtime.model primitives) parameters arguments state =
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
companion of `ParametersTyped`) in the fresh frame `CertiLean.Source.Model.enter state` of a state whose
objects lie below `next` gives a state with the invariant. -/
theorem HeapInvariant.bindParams_enter {primitives : CertiLean.Runtime.Primitives}
    {context : ShapeContext} {parameters : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} {state entryState : CertiLean.Runtime.State}
    (shaped : ParametersShaped context state.heap parameters arguments)
    (below : state.HeapBelowNext)
    (bound : bindParams (CertiLean.Runtime.model primitives) parameters arguments
      (CertiLean.Source.Model.enter state) = some entryState) :
    HeapInvariant context entryState := by
  obtain ⟨heap_eq, next_eq, shaped'⟩ :=
    bindParams_shaped (state := CertiLean.Source.Model.enter state) bound shaped
      (fun _ _ read => nomatch read)
  refine ⟨?_, shaped'⟩
  intro address object lookup
  rw [heap_eq] at lookup
  rw [next_eq]
  exact below address object lookup

/-- **The return of a call.** If the arguments bind in the fresh frame
`CertiLean.Source.Model.enter state` of the caller state `state` to `entryState`, and a run of
the callee body returns from `entryState` in `bodyState`, keeping the shapes of the heap and
ending with its objects below `next` (`ReturnShaped`, which `HeapInvariant.exec` gives for a body
accepted by `codeShapeOk`), then the call is a shape step from `state` to the caller state after
the return, `CertiLean.Source.Model.leave state bodyState`. -/
theorem ShapeStep.leave {primitives primitives' : CertiLean.Runtime.Primitives}
    {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : Option ObjectShape}
    {value : CertiLean.Runtime.Value}
    (bound : bindParams (CertiLean.Runtime.model primitives) parameters arguments
      (CertiLean.Source.Model.enter state) = some entryState)
    (returned : ReturnShaped (primitives := primitives') result entryState
      (.returned value bodyState)) :
    ShapeStep state (CertiLean.Source.Model.leave state bodyState) := by
  obtain ⟨kept, below, _⟩ := returned
  rw [(CertiLean.Runtime.State.heap_next_of_bindParams bound).1] at kept
  exact ⟨kept, fun _ => below, fun _ => rfl⟩

/-- **The call knot.** If the literal and boxing primitives are the concrete relations, the
primitive calls `prim` are shaped and every body of `P` is checked (`ModuleShaped`), every closed
call of `P` over `prim` is shaped: from a state whose objects lie below `next`, on arguments with
the parameter shapes of the callee, it is a `ShapeStep` and returns a value of the callee's result
shape. With `primitives := Source.Model.prims` and `prim := Source.Model.prim` this is the closed
call relation of the top half (`Source.Model.Certificate.topHalf`). -/
theorem closedCall_callsShaped {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : CertiLean.Runtime.Primitives}
    {prim : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (primitiveCalls : CallsShaped P signature prim)
    (module : ModuleShaped P signature) :
    CallsShaped P signature
      (CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
        CertiLean.Source.Model.enter CertiLean.Source.Model.leave) := by
  intro name arguments state state' result call
  refine CertiLean.Source.closedCall_induction (rt := CertiLean.Runtime.model primitives)
    (P := P) (prim := prim) (enter := CertiLean.Source.Model.enter)
    (leave := CertiLean.Source.Model.leave)
    (T := fun (name : Name) (arguments : List CertiLean.Runtime.Value)
      (state state' : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) =>
      ArgumentsShaped P signature name state.heap arguments → state.HeapBelowNext →
        ShapeStep state state' ∧ Shaped state'.heap (signature.result name) result)
    (fun name arguments state state' result primitive =>
      primitiveCalls name arguments state state' result primitive) ?_ call
  intro R _ refined d member body value arguments state entryState result bodyState bound
    execution shaped below
  have entry : HeapInvariant (signature.locals d.name) entryState :=
    HeapInvariant.bindParams_enter (shaped d member rfl) below bound
  have entryHeap : entryState.heap = state.heap :=
    (bindParams_shaped (context := signature.locals d.name) (state := CertiLean.Source.Model.enter state)
      bound (shaped d member rfl) (fun _ _ read => nomatch read)).1
  have run : ReturnShaped (primitives := { primitives with call := R })
      (signature.result d.name) entryState (.returned result bodyState) :=
    HeapInvariant.exec (primitives := { primitives with call := R }) literal
      ⟨boxing.box, boxing.unbox⟩ refined execution (module d member body value) entry
  obtain ⟨kept, below', resultShaped⟩ := run
  rw [entryHeap] at kept
  exact ⟨⟨kept, fun _ => below', fun _ => rfl⟩, resultShaped⟩

end CertiLean.Simulation.Concrete.Heap
