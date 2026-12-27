/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Ownership.TypedVerdict
public import CertiLean.Simulation.Concrete.Closure.Erased

/-!
# Field types of the heap

`LayoutsHold` gives the layout of the value of a variable from its type, but not the layouts of
the values in the fields of its cell: an object projection `oproj` reads a field whose layout it
does not know. Here a ghost heap typing `typed : Address → Option Name` gives each typed cell one
type name, and a table `fields typeName tag index` gives the type name of the object field `index`
of the constructor of tag `tag` of `typeName`, where that field has one. For every program and
every state:

* `DeepAt layouts typed typeName state value`: `value` has the layout of `typeName` (`LayoutAt`),
  and a heap reference among it is typed `typeName`. `DeepAt.mono`: it survives a larger typing.
  `DeepAt.erased`: the erased value is of `DeepAt` at a type whose constructor of tag 0 is not a
  reference.
* `HeapTyped layouts fields typed state`: every typed address is below the next address, and every
  object field with a field type of a present typed constructor cell holds a value of `DeepAt` at
  that type.
* `DeepAt.objectProjection`: an object projection of a value of `DeepAt` reads, at a field with a
  field type at the tag of the value, a value of `DeepAt` at that type.
* `CellsKept state state'`: a step keeps the layouts (`LayoutsKept`) and the tag and the object
  fields of every cell below the old next address. `DeepAt.kept` (at `LayoutsKept`) and
  `HeapTyped.kept`: both survive it. `CellsKept.trans`: two such steps keep the cells together.
* `CellsKept.allocate`, `CellsKept.constructorAllocation`: an allocation and a constructor keep the
  cells. `Primitives.KeepsCells` (`Primitives.Keeps` at `CellsKept`), `prims_keepsCells`,
  `evalLet_cellsKept`: primitives that keep the cells, those of the source model, and every `let`
  under them whose call keeps them; `Primitives.KeepsCells.keepsLayouts`: such primitives keep the
  layouts.
* `HeapTyped.constructorAllocation`: a constructor whose fields with a field type hold values of
  `DeepAt` at those types gives a larger typing that keeps `HeapTyped` and at which the value of
  the constructor is of `DeepAt` at its type.
* `HeapTyped.objectSet`: an object store into a typed cell of a value of `DeepAt` at the type of
  the field (if it has one) keeps `HeapTyped`.
* `DeepsHold layouts fields types state`: a typing at which `state` is of `HeapTyped` and every
  variable of `types` of `DeepAt` at its type (`VarsDeep`); it gives `LayoutsHold`
  (`DeepsHold.layoutsHold`), and the write of a value of `DeepAt` keeps it
  (`DeepsHold.writeTyped`).
* `DeepsAbove layouts fields types above state`: `DeepsHold` at a typing that types every address
  of a base typing `above` alike (`DeepsAbove.deepsHold`; `DeepsHold.above` at no base typing).
  Each step lemma below is proved once as `DeepsAbove.<step>`, which keeps the typing of every
  address of the base, such as the addresses of a caller; `DeepsHold.<step>` is its corollary at
  no base typing.
* `DeepsAbove.writeLarger`: a step that keeps the layouts and the variables and gives a larger
  typing of `HeapTyped`, followed by the write of a value of `DeepAt` at it, keeps `DeepsAbove`.
  `DeepsAbove.writeCall`: so does the write of a `let` of a call whose call relation gives such a
  typing at which its result is of `DeepAt` at the type of the variable (a call of a typed result).
* `DeepsHold.writeProjection`: the write of a `let` of an object projection whose field type at
  every tag of its base is the type of its variable keeps `DeepsHold`.
  `DeepsHold.writeProjectionTyped`: the same for a `let` of the decidable check
  `projectionTyped` (the field type at every tag below a constructor count `ctors`).
* `DeepsHold.objectSetDeep`: an object store into a variable of a value of `DeepAt` at the field
  type at every tag of the target keeps `DeepsHold`; `DeepsHold.objectSet`: the same for the value
  of a variable whose type is that field type. `DeepsHold.objectSetTyped`: the same for an object
  store that the decidable check `objectSetTyped` accepts (a variable of the field type or an erased
  argument at every tag below `ctors`).
* `DeepsHold.kept`: a step that keeps the cells (`CellsKept`) and the variables keeps
  `DeepsHold`; a word store (`CellsKept.usizeSet`) and a byte store (`CellsKept.scalarSet`) keep
  the cells.
* `DeepsHold.writeUntyped`: after such a step, the write of a variable without a type in `types`
  keeps `DeepsHold` (an object projection or a constructor allocation of such a variable).
  `DeepsHold.writeUntypedLet`: the write of every `let` of such a variable, under primitives that
  keep the cells and the locals and calls that keep both.
* `DeepsHold.writeCtor`: the write of a `let` of a constructor that the decidable check
  `ctorFieldsTyped` accepts (its variable has no type, `CellsKept.constructorAllocation`, or its
  arguments with a field type pass `argsTyped`: variables of that type, `VarsDeep.ofEvalArgs`, or
  erased where that type has `DeepAt.erased`) keeps `DeepsHold`.
* `DeepsAbove.writeCallTyped`: the write of a `let` of a call that the decidable check
  `callTyped` accepts (a function with a signature, arguments of `argsTyped` at its argument types,
  `VarsDeep.ofArgsTyped`, and a variable of its result type) keeps `DeepsAbove` when every function
  with a signature has the contract `CallTyped` (typed arguments to a larger typing and a typed
  result).
* `DeepsHold.writeLet`: the write of a `let` that the decidable check `letDeepsTyped` accepts
  (`projectionTyped`, `ctorFieldsTyped`, or an object projection of a variable without a type)
  keeps `DeepsHold`.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `DeepAt layouts typed typeName state value`: `value` has the layout of `typeName` in `state`
(`LayoutAt`), and a heap reference among it is typed `typeName` by the ghost heap typing
`typed`. -/
def DeepAt (layouts : Name → Nat → Option CtorInfo) (typed : Address → Option Name)
    (typeName : Name) (state : Runtime.State) (value : Runtime.Value) : Prop :=
  LayoutAt layouts typeName state value ∧
    ∀ address, value = .heap address → typed address = some typeName

/-- `HeapTyped layouts fields typed state`: every address typed by `typed` is below the next
address of `state`, and at a present constructor cell there of type `typeName` every object field
`index` with a field type `fields typeName tag index = some fieldType` at the tag `tag` of the cell
holds a value of `DeepAt` at `fieldType`. -/
def HeapTyped (layouts : Name → Nat → Option CtorInfo) (fields : Name → Nat → Nat → Option Name)
    (typed : Address → Option Name) (state : Runtime.State) : Prop :=
  ∀ address typeName, typed address = some typeName → address < state.next ∧
    ∀ object objectFields usizeFields scalarBytes, state.heap address = some object →
      object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ index fieldType value, fields typeName object.header.tag index = some fieldType →
          objectFields[index]? = some value → DeepAt layouts typed fieldType state value

/-- `DeepAt` survives a typing that types every address of the old one alike. -/
theorem DeepAt.mono {layouts : Name → Nat → Option CtorInfo} {typed typed' : Address → Option Name}
    {typeName : Name} {state : Runtime.State} {value : Runtime.Value}
    (hsub : ∀ address name, typed address = some name → typed' address = some name)
    (h : DeepAt layouts typed typeName state value) : DeepAt layouts typed' typeName state value :=
  ⟨h.1, fun address he => hsub _ _ (h.2 address he)⟩

/-- `DeepAt` survives a step that keeps the layouts. -/
theorem DeepAt.kept {layouts : Name → Nat → Option CtorInfo} {typed : Address → Option Name}
    {typeName : Name} {state state' : Runtime.State} {value : Runtime.Value}
    (hkept : LayoutsKept state state') (h : DeepAt layouts typed typeName state value) :
    DeepAt layouts typed typeName state' value :=
  ⟨LayoutAt.kept hkept h.1, h.2⟩

/-- **The erased value is deep where constructor 0 has no reference**: `Value.erased` (the case tag
0 and no heap reference) is of `DeepAt` at every `typeName` whose constructor of tag 0 in `layouts`
is not a reference, at every typing and in every state. -/
theorem DeepAt.erased {layouts : Name → Nat → Option CtorInfo} {typed : Address → Option Name}
    {typeName : Name} {state : Runtime.State}
    (h : (layouts typeName 0).any (fun info => !info.isRef) = true) :
    DeepAt layouts typed typeName state Runtime.Value.erased := by
  obtain ⟨info, hinfo, href⟩ := (Option.any_eq_true _ _).mp h
  have href : info.isRef = false := by simpa using href
  have hne : ∀ address, Runtime.Value.erased ≠ .heap address := fun _ he => by
    simp [Runtime.Value.erased] at he
  refine ⟨⟨fun _ he => absurd he (hne _), fun tag htag => ?_⟩, fun _ he => absurd he (hne _)⟩
  simp only [Runtime.Value.erased, Value.caseTag?, Option.some.injEq] at htag
  subst htag
  exact ⟨info, hinfo, by simpa [href] using hne⟩

/-- **An object projection reads a value of its field type**: in a state of `HeapTyped`, the
object projection at `index` of a value of `DeepAt` at `typeName` whose case tag is `tag` reads a
value of `DeepAt` at `fields typeName tag index`. For every program and every state. -/
theorem DeepAt.objectProjection {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {typed : Address → Option Name}
    {typeName fieldType : Name} {state state' : Runtime.State} {value result : Runtime.Value}
    {tag index : Nat} (hheap : HeapTyped layouts fields typed state)
    (h : DeepAt layouts typed typeName state value) (htag : value.caseTag? state = some tag)
    (hfield : fields typeName tag index = some fieldType)
    (hproj : ObjectProjection index value state state' result) :
    DeepAt layouts typed fieldType state result := by
  cases hproj with
  | constructor hlookup hpayload hget =>
      simp only [Value.caseTag?, hlookup, Option.map_some, Option.some.injEq] at htag
      exact (hheap _ _ (h.2 _ rfl)).2 _ _ _ _ hlookup hpayload _ _ _ (by rw [htag]; exact hfield)
        hget

/-- `CellsKept state state'`: a step from `state` to `state'` keeps the layouts (`LayoutsKept`),
and every cell of `state'` below the next address of `state` is a cell of `state` with its tag and
its object fields. -/
def CellsKept (state state' : Runtime.State) : Prop :=
  LayoutsKept state state' ∧ ∀ address, address < state.next → ∀ object',
    state'.heap address = some object' → ∃ object, state.heap address = some object ∧
      object'.header.tag = object.header.tag ∧ ∀ objectFields usizeFields scalarBytes,
        object'.payload = .constructor objectFields usizeFields scalarBytes →
          ∃ usizeFields' scalarBytes',
            object.payload = .constructor objectFields usizeFields' scalarBytes'

/-- `HeapTyped` survives a step that keeps the tags and the object fields of the cells. -/
theorem HeapTyped.kept {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {typed : Address → Option Name}
    {state state' : Runtime.State} (hkept : CellsKept state state')
    (h : HeapTyped layouts fields typed state) : HeapTyped layouts fields typed state' := by
  intro address typeName htyped
  obtain ⟨hlt, hcells⟩ := h address typeName htyped
  refine ⟨Nat.lt_of_lt_of_le hlt hkept.1.1, fun object' objectFields _ _ hlookup' hpayload'
    index fieldType value hfield hget => ?_⟩
  obtain ⟨object, hlookup, htag, hsame⟩ := hkept.2 address hlt object' hlookup'
  obtain ⟨_, _, hpayload⟩ := hsame _ _ _ hpayload'
  exact (hcells object objectFields _ _ hlookup hpayload index fieldType value
    (by rw [← htag]; exact hfield) hget).kept hkept.1

/-- An allocation keeps the cells: it adds a cell at the old next address. For every state and
every object. -/
theorem CellsKept.allocate (state : Runtime.State) (object : HeapObject) :
    CellsKept state (state.allocate object).1 :=
  ⟨LayoutsKept.allocate state object, fun address hlt object' hlookup =>
    ⟨object', (Heap.insert_other state.heap state.next address _ (Nat.ne_of_lt hlt)).symm.trans
      hlookup, rfl, fun _ _ _ hpayload => ⟨_, _, hpayload⟩⟩⟩

/-- A constructor allocation keeps the cells: it keeps the state or allocates
(`CellsKept.allocate`). -/
theorem CellsKept.constructorAllocation {state state' : Runtime.State} {info : CtorInfo}
    {values : List Runtime.Value} {result : Runtime.Value}
    (halloc : ConstructorAllocation info values state state' result) : CellsKept state state' := by
  refine ⟨LayoutsKept.constructorAllocation halloc, fun address hlt object' hlookup => ?_⟩
  have heq : (state.constructorAllocation info values).1 = state' :=
    congrArg Prod.fst (ConstructorAllocation.iff_constructorAllocation_eq.mp halloc)
  subst heq
  unfold State.constructorAllocation at hlookup
  split at hlookup
  · exact ⟨object', hlookup, rfl, fun _ _ _ hpayload => ⟨_, _, hpayload⟩⟩
  · exact (CellsKept.allocate _ _).2 address hlt object' hlookup

/-- **A constructor of typed fields is typed**: a constructor `info` with as many fields as it
has, of the layout of the constructor of its tag in `layouts typeName`, whose fields with a field
type hold values of `DeepAt` at those types, gives a typing that types every address of `typed`
alike, keeps `HeapTyped` and at which its value is of `DeepAt` at `typeName`. For every
constructor and every state. -/
theorem HeapTyped.constructorAllocation {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {typed : Address → Option Name} {typeName : Name}
    {info info' : CtorInfo} {values : List Runtime.Value} {state state' : Runtime.State}
    {result : Runtime.Value} (h : HeapTyped layouts fields typed state)
    (hsize : values.length = info.size)
    (halloc : ConstructorAllocation info values state state' result)
    (hinfo : layouts typeName info.cidx = some info') (hsame : sameLayout info' info = true)
    (hvalues : ∀ index fieldType value, fields typeName info.cidx index = some fieldType →
      values[index]? = some value → DeepAt layouts typed fieldType state value) :
    ∃ typed' : Address → Option Name,
      (∀ address name, typed address = some name → typed' address = some name) ∧
        HeapTyped layouts fields typed' state' ∧ DeepAt layouts typed' typeName state' result := by
  have hlayout := LayoutAt.ofAllocation hsize halloc hinfo hsame
  have hkept := LayoutsKept.constructorAllocation halloc
  cases hscalar : info.isScalar with
  | true =>
      obtain ⟨rfl, rfl⟩ := (ConstructorAllocation.scalar_iff hscalar).1 halloc
      exact ⟨typed, fun _ _ h => h, h, hlayout, fun _ he => by cases he⟩
  | false =>
      have halloc' := (ConstructorAllocation.reference_iff hscalar).1 halloc
      simp only [State.allocateConstructor, State.allocate, Prod.mk.injEq] at halloc'
      obtain ⟨rfl, rfl⟩ := halloc'
      have hsub : ∀ address name, typed address = some name →
          (fun a => if a = state.next then some typeName else typed a) address = some name :=
        fun address name hname => by
          simp only [Nat.ne_of_lt (h address name hname).1, ite_false]
          exact hname
      refine ⟨_, hsub, fun address name hname => ?_, hlayout, fun _ he => by cases he; simp⟩
      by_cases haddress : address = state.next
      · subst haddress
        simp only [ite_true, Option.some.injEq] at hname
        subst hname
        refine ⟨Nat.lt_succ_self _, fun object objectFields _ _ hlookup hpayload index fieldType
          value hfield hget => ?_⟩
        simp only [Heap.insert_self, Option.some.injEq] at hlookup
        subst hlookup
        simp only [HeapObject.initialConstructor, Payload.constructor.injEq] at hpayload hfield
        obtain ⟨rfl, -, -⟩ := hpayload
        exact ((hvalues index fieldType value hfield hget).mono hsub).kept hkept
      · simp only [haddress, ite_false] at hname
        obtain ⟨hlt, hcells⟩ := h.kept (CellsKept.constructorAllocation halloc) address name hname
        exact ⟨hlt, fun object objectFields _ _ hlookup hpayload index fieldType value hfield
          hget => (hcells object objectFields _ _ hlookup hpayload index fieldType value hfield
            hget).mono hsub⟩

/-- **An object store of a typed value keeps the heap typed**: in a state of `HeapTyped`, an
object store at `index` into a value of `DeepAt` at `typeName` whose case tag is `tag`, of a value
of `DeepAt` at the field type `fields typeName tag index` where there is one, keeps `HeapTyped`.
For every program and every state. -/
theorem HeapTyped.objectSet {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {typed : Address → Option Name} {typeName : Name}
    {state state' : Runtime.State} {target value : Runtime.Value} {tag index : Nat}
    (h : HeapTyped layouts fields typed state)
    (htarget : DeepAt layouts typed typeName state target)
    (htag : target.caseTag? state = some tag)
    (hvalue : ∀ fieldType, fields typeName tag index = some fieldType →
      DeepAt layouts typed fieldType state value)
    (hset : ObjectSet target index value state state') : HeapTyped layouts fields typed state' := by
  have hkept := LayoutsKept.objectSet hset
  cases hset with
  | constructor hlookup hpayload hindex _ =>
      rename_i object address objectFields usizeFields scalarBytes _
      simp only [Value.caseTag?, hlookup, Option.map_some, Option.some.injEq] at htag
      have htyped := htarget.2 _ rfl
      intro address' name hname
      obtain ⟨hlt, hcells⟩ := h address' name hname
      refine ⟨hlt, fun object' objectFields' _ _ hlookup' hpayload' j fieldType v hfield hget => ?_⟩
      by_cases haddress : address' = address
      · subst haddress
        rw [htyped, Option.some.injEq] at hname
        subst hname
        simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at hlookup'
        subst hlookup'
        simp only [HeapObject.withObjectField, hpayload, Payload.constructor.injEq] at hpayload' hfield
        obtain ⟨rfl, -, -⟩ := hpayload'
        by_cases hj : index = j
        · subst hj
          rw [List.getElem?_set_self hindex, Option.some.injEq] at hget
          subst hget
          exact (hvalue fieldType (by rw [← htag]; exact hfield)).kept hkept
        · rw [List.getElem?_set_ne hj] at hget
          exact (hcells object objectFields _ _ hlookup hpayload j fieldType v hfield hget).kept
            hkept
      · simp only [State.replaceObject, Heap.insert_other _ _ _ _ haddress] at hlookup'
        exact (hcells object' objectFields' _ _ hlookup' hpayload' j fieldType v hfield hget).kept
          hkept

/-- A step that keeps the heap and does not lower the next address keeps the cells. -/
theorem CellsKept.ofHeap {state state' : Runtime.State} (hheap : state'.heap = state.heap)
    (hnext : state.next ≤ state'.next) : CellsKept state state' :=
  ⟨LayoutsKept.ofHeap hheap hnext, fun _ _ object hlookup =>
    ⟨object, hheap ▸ hlookup, rfl, fun _ _ _ hpayload => ⟨_, _, hpayload⟩⟩⟩

/-- Every state keeps its cells. -/
theorem CellsKept.refl (state : Runtime.State) : CellsKept state state :=
  CellsKept.ofHeap rfl (Nat.le_refl _)

/-- Two steps that keep the cells keep them together. For every three states. -/
theorem CellsKept.trans {state state' state'' : Runtime.State} (h : CellsKept state state')
    (h' : CellsKept state' state'') : CellsKept state state'' := by
  refine ⟨h.1.trans h'.1, fun address hlt object'' hlookup'' => ?_⟩
  obtain ⟨object', hlookup', htag', hfields'⟩ :=
    h'.2 address (Nat.lt_of_lt_of_le hlt h.1.1) object'' hlookup''
  obtain ⟨object, hlookup, htag, hfields⟩ := h.2 address hlt object' hlookup'
  refine ⟨object, hlookup, htag'.trans htag,
    fun objectFields usizeFields scalarBytes hpayload => ?_⟩
  obtain ⟨usizeFields', scalarBytes', hpayload'⟩ :=
    hfields' objectFields usizeFields scalarBytes hpayload
  exact hfields objectFields usizeFields' scalarBytes' hpayload'

/-- The primitive transitions of a `let` besides the calls and the reference effects keep the
cells: `Primitives.Keeps` at `CellsKept`. -/
def _root_.CertiLean.Runtime.Primitives.KeepsCells (primitives : Primitives) : Prop :=
  primitives.Keeps CellsKept

/-- Primitives that keep the cells keep the layouts (`Primitives.Keeps.mono`). -/
theorem _root_.CertiLean.Runtime.Primitives.KeepsCells.keepsLayouts {primitives : Primitives}
    (h : primitives.KeepsCells) : primitives.KeepsLayouts :=
  Primitives.Keeps.mono h fun _ _ hkept => hkept.1

/-- The primitives of the source model keep the cells (`prims_keeps` at `CellsKept`). -/
theorem prims_keepsCells : Model.prims.KeepsCells :=
  prims_keeps CellsKept.refl CellsKept.allocate

/-- A `let` keeps the cells under primitives that keep them, when a full application of it is a
call of `R` that keeps them (`evalLet_keeps` at `CellsKept`). For every program and every
`let`. -/
theorem evalLet_cellsKept {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} (hprims : primitives.KeepsCells)
    {state state' : (Source.withCall (ghostRC (model primitives)) R).State} {ty : Expr}
    {value : LetValue .impure} {result : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hcalls : ∀ f args, value = .fap f args → ∀ (values : List Runtime.Value)
      (s' : Runtime.State) (v : Runtime.Value),
      EvalArgs (Source.withCall (ghostRC (model primitives)) R) state args.toList values →
      R f values state s' v → CellsKept state s')
    (h : EvalLet (Source.withCall (ghostRC (model primitives)) R) state ty value state' result) :
    CellsKept state state' :=
  evalLet_keeps CellsKept.refl CellsKept.constructorAllocation hprims hcalls h

/-- A replacement of a present cell by a cell of its shape with its object fields keeps the
cells. -/
theorem CellsKept.replaceObject {state : Runtime.State} {address : Address}
    {object object' : HeapObject} (hlookup : state.heap address = some object)
    (hshape : ShapeKept object object')
    (hfields : ∀ objectFields usizeFields scalarBytes,
      object'.payload = .constructor objectFields usizeFields scalarBytes →
        ∃ usizeFields' scalarBytes',
          object.payload = .constructor objectFields usizeFields' scalarBytes') :
    CellsKept state (state.replaceObject address object') := by
  refine ⟨LayoutsKept.replaceObject hlookup hshape, fun address' _ object'' hlookup' => ?_⟩
  by_cases haddress : address' = address
  · subst haddress
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at hlookup'
    subst hlookup'
    exact ⟨object, hlookup, hshape.1, hfields⟩
  · simp only [State.replaceObject, Heap.insert_other _ _ _ _ haddress] at hlookup'
    exact ⟨object'', hlookup', rfl, fun _ _ _ hpayload => ⟨_, _, hpayload⟩⟩

/-- A word store keeps the cells: it keeps the tag and the object fields of its cell. -/
theorem CellsKept.usizeSet {state state' : Runtime.State} {target value : Runtime.Value}
    {index : Nat} (hset : USizeSet target index value state state') : CellsKept state state' := by
  cases hset with
  | constructor hlookup hpayload _ _ =>
      refine CellsKept.replaceObject hlookup (ShapeKept.withUSizeField ..) fun _ _ _ h => ?_
      simp only [HeapObject.withUSizeField, hpayload, Payload.constructor.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨_, _, hpayload⟩

/-- A byte store keeps the cells: it keeps the tag and the object fields of its cell. -/
theorem CellsKept.scalarSet {byteOrder : ByteOrder} {state state' : Runtime.State}
    {target value : Runtime.Value} {index offset : Nat} {type : Expr}
    (hset : ScalarSet byteOrder target index offset value type state state') :
    CellsKept state state' := by
  cases hset with
  | constructor hlookup hpayload _ _ _ hbound =>
      refine CellsKept.replaceObject hlookup (ShapeKept.withScalarBytes _ _ _ fun _ _ _ h => ?_)
        fun _ _ _ h => ?_
      · rw [hpayload] at h
        cases h
        exact hbound
      · simp only [HeapObject.withScalarBytes, hpayload, Payload.constructor.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact ⟨_, _, hpayload⟩

/-- `VarsDeep layouts typed types state`: every variable `x` with `(x, typeName) ∈ types` holds in
`state` a value of `DeepAt` at `typeName`. -/
def VarsDeep (layouts : Name → Nat → Option CtorInfo) (typed : Address → Option Name)
    (types : List (FVarId × Name)) (state : Runtime.State) : Prop :=
  ∀ x typeName value, (x, typeName) ∈ types → state.read x = some value →
    DeepAt layouts typed typeName state value

/-- `VarsDeep` survives a step that keeps the layouts and the values of the variables. -/
theorem VarsDeep.kept {layouts : Name → Nat → Option CtorInfo} {typed : Address → Option Name}
    {types : List (FVarId × Name)} {state state' : Runtime.State}
    (hkept : LayoutsKept state state') (hreads : ∀ x, state'.read x = state.read x)
    (h : VarsDeep layouts typed types state) : VarsDeep layouts typed types state' :=
  fun x typeName value hmem hread => (h x typeName value hmem ((hreads x).symm.trans hread)).kept
    hkept

/-- `DeepsHold layouts fields types state`: a ghost heap typing makes `state` heap typed
(`HeapTyped`) and every variable of `types` of `DeepAt` at its type (`VarsDeep`). -/
def DeepsHold (layouts : Name → Nat → Option CtorInfo) (fields : Name → Nat → Nat → Option Name)
    (types : List (FVarId × Name)) (state : Runtime.State) : Prop :=
  ∃ typed, HeapTyped layouts fields typed state ∧ VarsDeep layouts typed types state

/-- `DeepsAbove layouts fields types above state`: a ghost heap typing that types every address of
the base typing `above` alike makes `state` heap typed (`HeapTyped`) and every variable of `types`
of `DeepAt` at its type (`VarsDeep`). A run that keeps it keeps the typing of every address that
`above` types, such as the heap typing of a caller. -/
def DeepsAbove (layouts : Name → Nat → Option CtorInfo) (fields : Name → Nat → Nat → Option Name)
    (types : List (FVarId × Name)) (above : Address → Option Name) (state : Runtime.State) : Prop :=
  ∃ typed, (∀ address name, above address = some name → typed address = some name) ∧
    HeapTyped layouts fields typed state ∧ VarsDeep layouts typed types state

/-- `DeepsAbove` at a base typing gives `DeepsHold`. -/
theorem DeepsAbove.deepsHold {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name} {state : Runtime.State}
    (h : DeepsAbove layouts fields types above state) : DeepsHold layouts fields types state :=
  let ⟨typed, _, hheap, hvars⟩ := h
  ⟨typed, hheap, hvars⟩

/-- `DeepsHold` is `DeepsAbove` at the base typing of no address. -/
theorem DeepsHold.above {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {state : Runtime.State} (h : DeepsHold layouts fields types state) :
    DeepsAbove layouts fields types (fun _ => none) state :=
  let ⟨typed, hheap, hvars⟩ := h
  ⟨typed, fun _ _ h => (by cases h), hheap, hvars⟩

/-- `DeepsHold` gives `LayoutsHold`. -/
theorem DeepsHold.layoutsHold {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {state : Runtime.State} (h : DeepsHold layouts fields types state) :
    LayoutsHold layouts types state :=
  let ⟨_, _, hvars⟩ := h
  fun x typeName value hmem hread => (hvars x typeName value hmem hread).1

/-- **A step that keeps the cells and the variables keeps `DeepsAbove`** (`HeapTyped.kept`,
`VarsDeep.kept`): a word store (`CellsKept.usizeSet`), a byte store (`CellsKept.scalarSet`), and
a step that keeps the heap (`CellsKept.ofHeap`) such as a reference effect under `ghostRC`. For
every program and every state. -/
theorem DeepsAbove.kept {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name}
    {state state' : Runtime.State} (hkept : CellsKept state state')
    (hreads : ∀ x, state'.read x = state.read x) (h : DeepsAbove layouts fields types above state) :
    DeepsAbove layouts fields types above state' :=
  let ⟨typed, hsub, hheap, hvars⟩ := h
  ⟨typed, hsub, hheap.kept hkept, hvars.kept hkept.1 hreads⟩

/-- `DeepsAbove.kept` at no base typing (`DeepsHold.above`, `DeepsAbove.deepsHold`). -/
theorem DeepsHold.kept {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {state state' : Runtime.State} (hkept : CellsKept state state')
    (hreads : ∀ x, state'.read x = state.read x) (h : DeepsHold layouts fields types state) :
    DeepsHold layouts fields types state' :=
  (DeepsAbove.kept hkept hreads h.above).deepsHold

/-- A write keeps `DeepsAbove` at a typing of it above the base typing (`hsub`) when the written
value is of `DeepAt` at every type of a variable of `types` with the name of the written variable
(`readsWrite`). -/
theorem DeepsAbove.writeTyped {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {typed : Address → Option Name}
    {types : List (FVarId × Name)}
    {above : Address → Option Name} {state : Runtime.State} {x : FVarId} {value : Runtime.Value}
    (hsub : ∀ address name, above address = some name → typed address = some name)
    (hx : ∀ y typeName, (y, typeName) ∈ types → y.name = x.name →
      DeepAt layouts typed typeName state value)
    (hheap : HeapTyped layouts fields typed state) (h : VarsDeep layouts typed types state) :
    DeepsAbove layouts fields types above (state.write x value) :=
  have hkept := CellsKept.ofHeap (state := state) (state' := state.write x value) rfl
    (Nat.le_refl _)
  ⟨typed, hsub, hheap.kept hkept,
    readsWrite (P := DeepAt layouts typed) (fun _ _ hv => hv.kept hkept.1) hx h⟩

/-- `DeepsAbove.writeTyped` at no base typing (`DeepsHold.above`, `DeepsAbove.deepsHold`). -/
theorem DeepsHold.writeTyped {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {typed : Address → Option Name}
    {types : List (FVarId × Name)} {state : Runtime.State} {x : FVarId} {value : Runtime.Value}
    (hx : ∀ y typeName, (y, typeName) ∈ types → y.name = x.name →
      DeepAt layouts typed typeName state value)
    (hheap : HeapTyped layouts fields typed state) (h : VarsDeep layouts typed types state) :
    DeepsHold layouts fields types (state.write x value) :=
  (DeepsAbove.writeTyped (above := fun _ => none) (fun _ _ h => (by cases h)) hx hheap h).deepsHold

/-- **A step to a larger typing and a write keep `DeepsAbove`**: from a state of `DeepsAbove`, a
step to `state'` that keeps the layouts and the values of the variables and gives, at every typing
of `HeapTyped` and `VarsDeep` in `state`, a larger typing of `HeapTyped` in `state'` at which
`value` is of `DeepAt` at every type of a variable of `types` with the name of `x`, followed by the
write of `value` to `x`, keeps `DeepsAbove` (`DeepAt.mono`, `VarsDeep.kept`,
`DeepsAbove.writeTyped`). A checked constructor (`DeepsAbove.writeCtor`) and a call of a typed
result (`DeepsAbove.writeCall`) are such steps. For every step and every state. -/
theorem DeepsAbove.writeLarger {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name} {state state' : Runtime.State} {x : FVarId}
    {value : Runtime.Value} (hkept : LayoutsKept state state')
    (hreads : ∀ y, state'.read y = state.read y)
    (hstep : ∀ typed, HeapTyped layouts fields typed state → VarsDeep layouts typed types state →
      ∃ typed', (∀ address name, typed address = some name → typed' address = some name) ∧
        HeapTyped layouts fields typed' state' ∧ ∀ y typeName, (y, typeName) ∈ types →
          y.name = x.name → DeepAt layouts typed' typeName state' value)
    (h : DeepsAbove layouts fields types above state) :
    DeepsAbove layouts fields types above (state'.write x value) :=
  let ⟨typed, habove, hheap, hvars⟩ := h
  let ⟨_, hsub, hheap', hx⟩ := hstep typed hheap hvars
  DeepsAbove.writeTyped (fun address name hname => hsub _ _ (habove address name hname)) hx hheap'
    (VarsDeep.kept hkept hreads fun z zType v hz hread => (hvars z zType v hz hread).mono hsub)

/-- **The write of a call of a typed result keeps `DeepsAbove`**: at a `let` `d` of a full
application `function args`, where the call of `R` at the values of `args` keeps the layouts and
the values of the variables and gives, at every typing of `HeapTyped` and `VarsDeep` in the caller
state, a larger typing of `HeapTyped` in its end state at which its result is of `DeepAt` at every
type of a variable of `types` with the name of the variable of `d`, the write of the call keeps
`DeepsAbove` (`DeepsAbove.writeLarger`). For every `let`, every call relation and every state. -/
theorem DeepsAbove.writeCall {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name} {d : LetDecl .impure} {function : Name}
    {args : Array (Arg .impure)} {s s' : Runtime.State} {v : Runtime.Value}
    (hd : d.value = .fap function args)
    (hcall : ∀ values, EvalArgs (ghostRC (model primitives)) s args.toList values →
      R function values s s' v → LayoutsKept s s' ∧ (∀ y, s'.read y = s.read y) ∧
        ∀ typed, HeapTyped layouts fields typed s → VarsDeep layouts typed types s →
          ∃ typed', (∀ address name, typed address = some name → typed' address = some name) ∧
            HeapTyped layouts fields typed' s' ∧ ∀ y typeName, (y, typeName) ∈ types →
              y.name = d.fvarId.name → DeepAt layouts typed' typeName s' v)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsAbove layouts fields types above s) :
    DeepsAbove layouts fields types above (s'.write d.fvarId v) := by
  have hinv : ∀ {type : Expr} {value : LetValue .impure}
      {t t' : (Source.withCall (ghostRC (model primitives)) R).State}
      {w : (Source.withCall (ghostRC (model primitives)) R).Value}, value = .fap function args →
      EvalLet (Source.withCall (ghostRC (model primitives)) R) t type value t' w →
      ∃ values, EvalArgs (ghostRC (model primitives)) t args.toList values ∧
        R function values t t' w := by
    intro type value t t' w hd hv
    cases hv with
    | fullApply hargs hc =>
        cases hd
        exact ⟨_, EvalArgs.ofWithCall hargs, hc⟩
    | _ => cases hd
  obtain ⟨values, hargs, hc⟩ := hinv hd hv
  obtain ⟨hkept, hreads, hstep⟩ := hcall values hargs hc
  exact DeepsAbove.writeLarger hkept hreads hstep h

/-- **The write of a variable without a type keeps `DeepsAbove`** after a step that keeps the
cells and the values of the variables (`DeepsAbove.kept`; `DeepsAbove.writeTyped` has no type to
check): as an object projection, which keeps the state (`CellsKept.ofHeap`), or a constructor
allocation (`CellsKept.constructorAllocation`). For every step and every state. -/
theorem DeepsAbove.writeUntyped {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name}
    {state state' : Runtime.State} {x : FVarId} {value : Runtime.Value}
    (hnone : types.all (fun entry => entry.1.name != x.name) = true)
    (hkept : CellsKept state state') (hreads : ∀ y, state'.read y = state.read y)
    (h : DeepsAbove layouts fields types above state) :
    DeepsAbove layouts fields types above (state'.write x value) :=
  let ⟨_, hsub, hheap, hvars⟩ := DeepsAbove.kept hkept hreads h
  DeepsAbove.writeTyped hsub (fun y _ hmem hy => by
    have hy' := List.all_eq_true.mp hnone _ hmem
    simp [hy] at hy') hheap hvars

/-- `DeepsAbove.writeUntyped` at no base typing (`DeepsHold.above`, `DeepsAbove.deepsHold`). -/
theorem DeepsHold.writeUntyped {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {state state' : Runtime.State} {x : FVarId} {value : Runtime.Value}
    (hnone : types.all (fun entry => entry.1.name != x.name) = true)
    (hkept : CellsKept state state') (hreads : ∀ y, state'.read y = state.read y)
    (h : DeepsHold layouts fields types state) :
    DeepsHold layouts fields types (state'.write x value) :=
  (DeepsAbove.writeUntyped hnone hkept hreads h.above).deepsHold

/-- **The write of a `let` of a variable without a type keeps `DeepsAbove`**, under primitives
that keep the cells and the locals and calls of `R` that keep both: the `let` keeps the cells
(`evalLet_cellsKept`) and the values of the variables (`evalLet_locals`), so its write keeps
`DeepsAbove` (`DeepsAbove.writeUntyped`). For every `let` and every state. -/
theorem DeepsAbove.writeUntypedLet {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name}
    (hprims : primitives.KeepsCells) (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → CellsKept s s')
    {d : LetDecl .impure} {s s' : Runtime.State} {v : Runtime.Value}
    (hnone : types.all (fun entry => entry.1.name != d.fvarId.name) = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsAbove layouts fields types above s) :
    DeepsAbove layouts fields types above (s'.write d.fvarId v) :=
  DeepsAbove.writeUntyped hnone
    (evalLet_cellsKept hprims (fun _ _ _ _ _ _ _ hc => hcall _ _ _ _ _ hc) hv)
    (fun y => congrFun (evalLet_locals hkeeps hlocals hv) y) h

/-- `DeepsAbove.writeUntypedLet` at no base typing (`DeepsHold.above`, `DeepsAbove.deepsHold`). -/
theorem DeepsHold.writeUntypedLet {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    (hprims : primitives.KeepsCells) (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → CellsKept s s')
    {d : LetDecl .impure} {s s' : Runtime.State} {v : Runtime.Value}
    (hnone : types.all (fun entry => entry.1.name != d.fvarId.name) = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsHold layouts fields types s) :
    DeepsHold layouts fields types (s'.write d.fvarId v) :=
  (DeepsAbove.writeUntypedLet hprims hkeeps hlocals hcall hnone hv h.above).deepsHold

/-- **The write of an object projection keeps `DeepsAbove`**: at a `let` `d` of an object
projection `oproj index base` of a variable `base` of type `baseType` in `types`, where at every
case tag `tag` of the value of `base` the field type `fields baseType tag index` is every type of a
variable of `types` with the name of the variable of `d`, the write of the projection keeps
`DeepsAbove` (`DeepAt.objectProjection`, `DeepsAbove.writeTyped`). For every `let` and every
state. -/
theorem DeepsAbove.writeProjection {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name}
    {d : LetDecl .impure} {index : Nat} {base : FVarId} {baseType : Name}
    {s s' : Runtime.State} {v : Runtime.Value} (hd : d.value = .oproj index base)
    (hbase : (base, baseType) ∈ types)
    (hfield : ∀ value tag, s.read base = some value → value.caseTag? s = some tag →
      ∀ y typeName, (y, typeName) ∈ types → y.name = d.fvarId.name →
        fields baseType tag index = some typeName)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsAbove layouts fields types above s) :
    DeepsAbove layouts fields types above (s'.write d.fvarId v) := by
  rw [hd] at hv
  obtain ⟨object, hread, hproj⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).1 hv
  have hproj : ObjectProjection index object s s' v := hproj
  obtain rfl := ObjectProjection.preservesState hproj
  obtain ⟨typed, hsub, hheap, hvars⟩ := h
  have htag : ∃ tag, object.caseTag? s' = some tag := by
    cases hproj with
    | constructor hlookup _ _ =>
        exact ⟨_, by simp only [Value.caseTag?, hlookup, Option.map_some]; rfl⟩
  obtain ⟨tag, htag⟩ := htag
  exact DeepsAbove.writeTyped hsub (fun y typeName hmem hy => DeepAt.objectProjection hheap
    (hvars base baseType object hbase hread) htag (hfield object tag hread htag y typeName hmem hy)
    hproj) hheap hvars

/-- `DeepsAbove.writeProjection` at no base typing (`DeepsHold.above`, `DeepsAbove.deepsHold`). -/
theorem DeepsHold.writeProjection {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {d : LetDecl .impure} {index : Nat} {base : FVarId} {baseType : Name}
    {s s' : Runtime.State} {v : Runtime.Value} (hd : d.value = .oproj index base)
    (hbase : (base, baseType) ∈ types)
    (hfield : ∀ value tag, s.read base = some value → value.caseTag? s = some tag →
      ∀ y typeName, (y, typeName) ∈ types → y.name = d.fvarId.name →
        fields baseType tag index = some typeName)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsHold layouts fields types s) :
    DeepsHold layouts fields types (s'.write d.fvarId v) :=
  (DeepsAbove.writeProjection hd hbase hfield hv h.above).deepsHold

/-- `projectionTyped ctors fields types d`: `d` is an object projection `oproj index base` of a
variable `base` with a type `baseType` in `types` at which, at every tag below `ctors baseType`,
the field type `fields baseType tag index` is every type in `types` of a variable with the name of
the variable of `d`. -/
def projectionTyped (ctors : Name → Nat) (fields : Name → Nat → Nat → Option Name)
    (types : List (FVarId × Name)) (d : LetDecl .impure) : Bool :=
  match d.value with
  | .oproj index base _ => types.any fun entry => entry.1.name == base.name &&
      (List.range (ctors entry.2)).all fun tag => types.all fun entry' =>
        entry'.1.name != d.fvarId.name || fields entry.2 tag index == some entry'.2
  | _ => false

/-- **The write of a checked object projection keeps `DeepsAbove`**: where every type has fewer
constructors than `ctors` gives, the write of a `let` that `projectionTyped` accepts keeps
`DeepsAbove` (`DeepsAbove.writeProjection`: the tag of the base is that of a constructor of its
type, so below `ctors`). For every `let` and every state. -/
theorem DeepsAbove.writeProjectionTyped {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name}
    {ctors : Name → Nat} {d : LetDecl .impure} {s s' : Runtime.State} {v : Runtime.Value}
    (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName)
    (hd : projectionTyped ctors fields types d = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsAbove layouts fields types above s) :
    DeepsAbove layouts fields types above (s'.write d.fvarId v) := by
  unfold projectionTyped at hd
  generalize hval : d.value = val at hd
  cases val
  case oproj index base _ =>
    obtain ⟨⟨b, baseType⟩, hmem, hentry⟩ := List.any_eq_true.mp hd
    obtain ⟨hb, htags⟩ := Bool.and_eq_true_iff.mp hentry
    obtain rfl : b = base := by
      cases b
      cases base
      cases beq_iff_eq.mp hb
      rfl
    refine DeepsAbove.writeProjection hval hmem
      (fun value tag hread htag y typeName hy hname => ?_) hv h
    obtain ⟨typed, -, -, hvars⟩ := h
    obtain ⟨info, hinfo, -⟩ := (hvars b baseType value hmem hread).1.2 tag htag
    have hall := List.all_eq_true.mp htags tag (List.mem_range.mpr (hctors _ _ _ hinfo))
    have hy' := List.all_eq_true.mp hall _ hy
    simp only [hname, bne_self_eq_false, Bool.false_or] at hy'
    exact beq_iff_eq.mp hy'
  all_goals simp at hd

/-- `DeepsAbove.writeProjectionTyped` at no base typing (`DeepsHold.above`,
`DeepsAbove.deepsHold`). -/
theorem DeepsHold.writeProjectionTyped {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {ctors : Name → Nat} {d : LetDecl .impure} {s s' : Runtime.State} {v : Runtime.Value}
    (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName)
    (hd : projectionTyped ctors fields types d = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsHold layouts fields types s) :
    DeepsHold layouts fields types (s'.write d.fvarId v) :=
  (DeepsAbove.writeProjectionTyped hctors hd hv h.above).deepsHold

/-- **An object store of a deep value keeps `DeepsAbove`**: in a state of `DeepsAbove`, an object
store at `index` into the value of a variable `x` of type `typeName` in `types`, of a value that is
of `DeepAt` at the field type `fields typeName tag index` at every case tag `tag` of the value of
`x` where there is one, at every typing of `VarsDeep`, keeps `DeepsAbove` (`HeapTyped.objectSet`).
The store of a variable of the field type (`DeepsAbove.objectSet`) and of the erased value at a
field type of `DeepAt.erased` are its instances. For every program and every state. -/
theorem DeepsAbove.objectSetDeep {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name}
    {state state' : Runtime.State} {x : FVarId} {typeName : Name}
    {target value : Runtime.Value} {index : Nat} (hx : (x, typeName) ∈ types)
    (htarget : state.read x = some target)
    (hvalue : ∀ typed, VarsDeep layouts typed types state → ∀ tag fieldType,
      target.caseTag? state = some tag → fields typeName tag index = some fieldType →
        DeepAt layouts typed fieldType state value)
    (hset : ObjectSet target index value state state')
    (h : DeepsAbove layouts fields types above state) :
    DeepsAbove layouts fields types above state' := by
  obtain ⟨typed, hsub, hheap, hvars⟩ := h
  have hkept := LayoutsKept.objectSet hset
  have hreads : ∀ z, state'.read z = state.read z := by
    cases hset
    exact fun _ => rfl
  have htag : ∃ tag, target.caseTag? state = some tag := by
    cases hset with
    | constructor hlookup _ _ _ =>
        exact ⟨_, by simp only [Value.caseTag?, hlookup, Option.map_some]; rfl⟩
  obtain ⟨tag, htag⟩ := htag
  exact ⟨typed, hsub, HeapTyped.objectSet hheap (hvars x typeName target hx htarget) htag
    (fun fieldType hfield => hvalue typed hvars tag fieldType htag hfield) hset,
    hvars.kept hkept hreads⟩

/-- `DeepsAbove.objectSetDeep` at no base typing (`DeepsHold.above`, `DeepsAbove.deepsHold`). -/
theorem DeepsHold.objectSetDeep {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {state state' : Runtime.State} {x : FVarId} {typeName : Name}
    {target value : Runtime.Value} {index : Nat} (hx : (x, typeName) ∈ types)
    (htarget : state.read x = some target)
    (hvalue : ∀ typed, VarsDeep layouts typed types state → ∀ tag fieldType,
      target.caseTag? state = some tag → fields typeName tag index = some fieldType →
        DeepAt layouts typed fieldType state value)
    (hset : ObjectSet target index value state state') (h : DeepsHold layouts fields types state) :
    DeepsHold layouts fields types state' :=
  (DeepsAbove.objectSetDeep hx htarget hvalue hset h.above).deepsHold

/-- **A typed object store keeps `DeepsAbove`**: in a state of `DeepsAbove`, an object store at
`index` into the value of a variable `x` of type `typeName` in `types`, of the value of a variable
`y` that has in `types` the field type `fields typeName tag index` at every case tag `tag` of the
value of `x` where there is one, keeps `DeepsAbove` (`DeepsAbove.objectSetDeep`). For every program
and every state. -/
theorem DeepsAbove.objectSet {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name}
    {state state' : Runtime.State} {x y : FVarId} {typeName : Name}
    {target value : Runtime.Value} {index : Nat} (hx : (x, typeName) ∈ types)
    (htarget : state.read x = some target) (hvalue : state.read y = some value)
    (hy : ∀ tag fieldType, target.caseTag? state = some tag →
      fields typeName tag index = some fieldType → (y, fieldType) ∈ types)
    (hset : ObjectSet target index value state state')
    (h : DeepsAbove layouts fields types above state) :
    DeepsAbove layouts fields types above state' :=
  DeepsAbove.objectSetDeep hx htarget (fun _ hvars tag fieldType htag hfield =>
    hvars y fieldType value (hy tag fieldType htag hfield) hvalue) hset h

/-- `DeepsAbove.objectSet` at no base typing (`DeepsHold.above`, `DeepsAbove.deepsHold`). -/
theorem DeepsHold.objectSet {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {state state' : Runtime.State} {x y : FVarId} {typeName : Name}
    {target value : Runtime.Value} {index : Nat} (hx : (x, typeName) ∈ types)
    (htarget : state.read x = some target) (hvalue : state.read y = some value)
    (hy : ∀ tag fieldType, target.caseTag? state = some tag →
      fields typeName tag index = some fieldType → (y, fieldType) ∈ types)
    (hset : ObjectSet target index value state state') (h : DeepsHold layouts fields types state) :
    DeepsHold layouts fields types state' :=
  (DeepsAbove.objectSet hx htarget hvalue hy hset h.above).deepsHold

/-- `objectSetTyped ctors layouts fields types x index arg`: the decidable check of an object store
`oset x[index] := arg` at `DeepsHold`: a variable of `types` with the name of `x` has a type
`typeName` at which, at every tag below `ctors typeName` with a field type
`fields typeName tag index`, `arg` is a variable with that type in `types`, or is erased where the
constructor of tag 0 of that type is not a reference (`DeepAt.erased`). -/
def objectSetTyped (ctors : Name → Nat) (layouts : Name → Nat → Option CtorInfo)
    (fields : Name → Nat → Nat → Option Name) (types : List (FVarId × Name)) (x : FVarId)
    (index : Nat) (arg : Arg .impure) : Bool :=
  types.any fun entry => entry.1.name == x.name &&
    (List.range (ctors entry.2)).all fun tag => (fields entry.2 tag index).all fun fieldType =>
      match arg with
      | .fvar a => types.any fun entry' => entry'.1.name == a.name && entry'.2 == fieldType
      | .erased => (layouts fieldType 0).any fun info => !info.isRef

/-- **The store of a checked object store keeps `DeepsAbove`**: with every tag of `layouts` below
`ctors`, an object store `oset x[index] := arg` that `objectSetTyped` accepts, of the value of
`arg`, keeps `DeepsAbove` (`DeepsAbove.objectSetDeep`: the tag of the target is below `ctors` by its
layout, and the stored value is of `DeepAt` at the field type by `VarsDeep` or `DeepAt.erased`).
For every program, every primitives, every calls and every state. -/
theorem DeepsAbove.objectSetTyped {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name}
    {ctors : Name → Nat} {state state' : Runtime.State} {x : FVarId} {index : Nat}
    {arg : Arg .impure} {target value : Runtime.Value}
    (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName)
    (hd : objectSetTyped ctors layouts fields types x index arg = true)
    (htarget : state.read x = some target)
    (harg : EvalArg (Source.withCall (ghostRC (model primitives)) R) state arg value)
    (hset : ObjectSet target index value state state')
    (h : DeepsAbove layouts fields types above state) :
    DeepsAbove layouts fields types above state' := by
  obtain ⟨⟨x', typeName⟩, hmem, hentry⟩ := List.any_eq_true.mp hd
  obtain ⟨hname, hall⟩ := Bool.and_eq_true_iff.mp hentry
  obtain rfl : x' = x := by
    cases x'
    cases x
    cases beq_iff_eq.mp hname
    rfl
  refine DeepsAbove.objectSetDeep hmem htarget (fun typed hvars tag fieldType htag hfield => ?_)
    hset h
  obtain ⟨info, hinfo, -⟩ := (hvars x' typeName target hmem htarget).1.2 tag htag
  have hi := List.all_eq_true.mp hall tag (List.mem_range.mpr (hctors _ _ _ hinfo))
  rw [hfield, Option.all_some] at hi
  cases arg with
  | erased =>
      obtain rfl := harg.erased_value
      exact DeepAt.erased hi
  | fvar a =>
      obtain ⟨⟨b, fieldType'⟩, hb, hbe⟩ := List.any_eq_true.mp hi
      obtain ⟨hbn, hft⟩ := Bool.and_eq_true_iff.mp hbe
      obtain rfl := beq_iff_eq.mp hft
      obtain rfl : b = a := by
        cases b
        cases a
        cases beq_iff_eq.mp hbn
        rfl
      exact hvars _ _ _ hb harg.fvar_read
  | type _ himpure => cases himpure

/-- `DeepsAbove.objectSetTyped` at no base typing (`DeepsHold.above`, `DeepsAbove.deepsHold`). -/
theorem DeepsHold.objectSetTyped {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {ctors : Name → Nat} {state state' : Runtime.State} {x : FVarId} {index : Nat}
    {arg : Arg .impure} {target value : Runtime.Value}
    (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName)
    (hd : objectSetTyped ctors layouts fields types x index arg = true)
    (htarget : state.read x = some target)
    (harg : EvalArg (Source.withCall (ghostRC (model primitives)) R) state arg value)
    (hset : ObjectSet target index value state state') (h : DeepsHold layouts fields types state) :
    DeepsHold layouts fields types state' :=
  (DeepsAbove.objectSetTyped hctors hd htarget harg hset h.above).deepsHold

/-- **The values of typed variable arguments are deep**: in a state of `VarsDeep`, an evaluation
of a list of arguments `args` gives, at every index where `args` has a variable `a` with
`(a, fieldType) ∈ types`, a value of `DeepAt` at `fieldType`. For every list of arguments. -/
theorem VarsDeep.ofEvalArgs {primitives : Primitives} {layouts : Name → Nat → Option CtorInfo}
    {typed : Address → Option Name} {types : List (FVarId × Name)} {state : Runtime.State}
    (h : VarsDeep layouts typed types state) :
    ∀ {args : List (Arg .impure)} {values : List (ghostRC (model primitives)).Value},
      EvalArgs (ghostRC (model primitives)) state args values →
      ∀ {index : Nat} {a : FVarId} {fieldType : Name} {value : Runtime.Value},
        args[index]? = some (.fvar a) → (a, fieldType) ∈ types → values[index]? = some value →
          DeepAt layouts typed fieldType state value
  | _, _, .nil, _, _, _, _, _, _, hvalue => by simp at hvalue
  | _, _, .cons harg _, 0, _, _, _, ha, hmem, hvalue => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      obtain rfl : _ = _ := Option.some.inj hvalue
      exact h _ _ _ hmem harg.fvar_read
  | _, _, .cons _ hrest, _ + 1, _, _, _, ha, hmem, hvalue => by
      simp only [List.getElem?_cons_succ] at ha hvalue
      exact VarsDeep.ofEvalArgs h hrest ha hmem hvalue

/-- `argsTyped layouts types args argType`: every argument of `args` at an index with a type
`argType index` is a variable with that type in `types`, or is erased where the constructor of tag 0
of that type is not a reference (`DeepAt.erased`). -/
def argsTyped (layouts : Name → Nat → Option CtorInfo) (types : List (FVarId × Name))
    (args : Array (Arg .impure)) (argType : Nat → Option Name) : Bool :=
  (List.range args.size).all fun index =>
    (argType index).all fun fieldType => match args.toList[index]? with
      | some (.fvar a) => types.any fun entry => entry.1.name == a.name && entry.2 == fieldType
      | some .erased => (layouts fieldType 0).any fun info => !info.isRef
      | _ => false

/-- **The values of checked arguments are deep**: in a state of `VarsDeep`, an evaluation of
arguments that `argsTyped` accepts gives, at every index with a type `argType index`, a value of
`DeepAt` at that type (`VarsDeep.ofEvalArgs`, `DeepAt.erased`). For every list of arguments. -/
theorem VarsDeep.ofArgsTyped {primitives : Primitives} {layouts : Name → Nat → Option CtorInfo}
    {typed : Address → Option Name} {types : List (FVarId × Name)} {state : Runtime.State}
    {args : Array (Arg .impure)} {argType : Nat → Option Name}
    {values : List (ghostRC (model primitives)).Value} (h : VarsDeep layouts typed types state)
    (hargs : argsTyped layouts types args argType = true)
    (hevals : EvalArgs (ghostRC (model primitives)) state args.toList values)
    {index : Nat} {fieldType : Name} {value : Runtime.Value} (hfield : argType index = some fieldType)
    (hget : values[index]? = some value) : DeepAt layouts typed fieldType state value := by
  have hlt : index < args.size := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp hget).1
    (Array.length_toList ▸ hevals.length_eq)
  have hi := List.all_eq_true.mp hargs index (List.mem_range.mpr hlt)
  rw [hfield, Option.all_some] at hi
  split at hi
  · rename_i a ha
    obtain ⟨⟨b, fieldType'⟩, hmem, hb⟩ := List.any_eq_true.mp hi
    obtain ⟨hb, hfieldType⟩ := Bool.and_eq_true_iff.mp hb
    obtain rfl : b = a := by
      cases b
      cases a
      cases beq_iff_eq.mp hb
      rfl
    obtain rfl := beq_iff_eq.mp hfieldType
    exact h.ofEvalArgs hevals ha hmem hget
  · rename_i ha
    obtain rfl := Option.some.inj (hget.symm.trans (hevals.getElem?_erased index ha))
    exact DeepAt.erased hi
  · cases hi

/-- `ctorFieldsTyped layouts fields types d`: `d` is a constructor `ctor info args`, and either no
variable of `types` has the name of the variable of `d`, or `d` has one argument per field and a
variable of `types` with that name has a type `typeName` that is every type in `types` of a
variable with that name, whose constructor of the tag of `info` has the layout of `info`
(`sameLayout`), and at whose field types `fields typeName info.cidx` the arguments pass
`argsTyped`. -/
def ctorFieldsTyped (layouts : Name → Nat → Option CtorInfo)
    (fields : Name → Nat → Nat → Option Name) (types : List (FVarId × Name))
    (d : LetDecl .impure) : Bool :=
  match d.value with
  | .ctor info args => types.all (fun entry => entry.1.name != d.fvarId.name) ||
      args.size == info.size && types.any fun entry => entry.1.name == d.fvarId.name &&
        (layouts entry.2 info.cidx).any (fun info' => sameLayout info' info) &&
        types.all (fun entry' => entry'.1.name != d.fvarId.name || entry'.2 == entry.2) &&
        argsTyped layouts types args (fields entry.2 info.cidx)
  | _ => false

/-- **The write of a checked constructor keeps `DeepsAbove`**: the write of a `let` that
`ctorFieldsTyped` accepts keeps `DeepsAbove`. At a variable without a type the allocation keeps the
cells (`CellsKept.constructorAllocation`, `DeepsAbove.writeUntyped`); at a typed one the arguments
with a field type hold values of `DeepAt` at those types (`VarsDeep.ofArgsTyped`),
so the allocation gives a larger typing that keeps `HeapTyped` and at which the new value is of
`DeepAt` at the type of its variable (`HeapTyped.constructorAllocation`), and the allocation keeps
the layouts and the variables (`DeepsAbove.writeLarger`). For every `let` and every state. -/
theorem DeepsAbove.writeCtor {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name}
    {d : LetDecl .impure} {s s' : Runtime.State} {v : Runtime.Value}
    (hd : ctorFieldsTyped layouts fields types d = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsAbove layouts fields types above s) :
    DeepsAbove layouts fields types above (s'.write d.fvarId v) := by
  unfold ctorFieldsTyped at hd
  generalize hval : d.value = val at hd hv
  cases val
  case ctor info args _ =>
    obtain ⟨values, hevals, halloc⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).1 hv
    have hevals := EvalArgs.ofWithCall hevals
    have halloc : ConstructorAllocation info values s s' v := halloc
    have hreads : ∀ x, s'.read x = s.read x := fun x => by
      rw [show s' = (s.constructorAllocation info values).1 from
        (congrArg Prod.fst (ConstructorAllocation.iff_constructorAllocation_eq.mp halloc)).symm]
      unfold State.constructorAllocation
      split <;> rfl
    rcases (Bool.or_eq_true _ _).mp hd with hnone | hd
    · exact DeepsAbove.writeUntyped hnone (CellsKept.constructorAllocation halloc) hreads h
    obtain ⟨hsize, hany⟩ := Bool.and_eq_true_iff.mp hd
    obtain ⟨⟨x, typeName⟩, -, hentry⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true] at hentry
    obtain ⟨⟨⟨-, hlayout⟩, hsame⟩, hargs⟩ := hentry
    obtain ⟨info', hinfo, hsame'⟩ := (Option.any_eq_true _ _).mp hlayout
    have hlen : values.length = info.size :=
      (Array.length_toList ▸ hevals.length_eq).trans (beq_iff_eq.mp hsize)
    refine DeepsAbove.writeLarger (LayoutsKept.constructorAllocation halloc) hreads
      (fun typed hheap hvars => ?_) h
    obtain ⟨typed', hsub, hheap', hdeep⟩ := hheap.constructorAllocation hlen halloc hinfo hsame'
      fun _ _ _ hfield hget => hvars.ofArgsTyped hargs hevals hfield hget
    refine ⟨typed', hsub, hheap', fun y typeName' hmem hy => ?_⟩
    have hy' := List.all_eq_true.mp hsame _ hmem
    simp only [hy, bne_self_eq_false, Bool.false_or] at hy'
    obtain rfl := beq_iff_eq.mp hy'
    exact hdeep
  all_goals simp at hd

/-- `DeepsAbove.writeCtor` at no base typing (`DeepsHold.above`, `DeepsAbove.deepsHold`). -/
theorem DeepsHold.writeCtor {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {d : LetDecl .impure} {s s' : Runtime.State} {v : Runtime.Value}
    (hd : ctorFieldsTyped layouts fields types d = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsHold layouts fields types s) :
    DeepsHold layouts fields types (s'.write d.fvarId v) :=
  (DeepsAbove.writeCtor hd hv h.above).deepsHold

/-- `CallTyped layouts fields R function argType resultType`: every call of `function` under `R`
keeps the layouts and the values of the variables, and from every typing of `HeapTyped` in its
start state at which every argument at an index with a type `argType index` is of `DeepAt` at that
type, gives a larger typing of `HeapTyped` in its end state at which its result is of `DeepAt` at
`resultType`: the contract of a callee of typed parameters and a typed result. -/
def CallTyped {primitives : Primitives} (layouts : Name → Nat → Option CtorInfo)
    (fields : Name → Nat → Nat → Option Name) (R : Source.CallRel (ghostRC (model primitives)))
    (function : Name) (argType : Nat → Option Name) (resultType : Name) : Prop :=
  ∀ values s s' v, R function values s s' v → LayoutsKept s s' ∧ (∀ y, s'.read y = s.read y) ∧
    ∀ typed, HeapTyped layouts fields typed s →
      (∀ index typeName value, argType index = some typeName → values[index]? = some value →
        DeepAt layouts typed typeName s value) →
      ∃ typed', (∀ address name, typed address = some name → typed' address = some name) ∧
        HeapTyped layouts fields typed' s' ∧ DeepAt layouts typed' resultType s' v

/-- `callTyped layouts types signature d`: `d` is a full application `function args` of a function
with a signature `signature function = some (argType, resultType)`, its arguments pass
`argsTyped` at `argType`, and every variable of `types` with the name of the variable of `d` has
the type `resultType`. -/
def callTyped (layouts : Name → Nat → Option CtorInfo) (types : List (FVarId × Name))
    (signature : Name → Option ((Nat → Option Name) × Name)) (d : LetDecl .impure) : Bool :=
  match d.value with
  | .fap function args => (signature function).any fun sig => argsTyped layouts types args sig.1 &&
      types.all fun entry => entry.1.name != d.fvarId.name || entry.2 == sig.2
  | _ => false

/-- **The write of a checked call keeps `DeepsAbove`**: the write of a `let` that `callTyped`
accepts keeps `DeepsAbove` when every function with a signature has the contract `CallTyped` at
it: its arguments are of `DeepAt` at the argument types (`VarsDeep.ofArgsTyped`), so the call gives
a larger typing at which its result is of `DeepAt` at the type of the variable
(`DeepsAbove.writeCall`). For every `let`, every call relation and every state. -/
theorem DeepsAbove.writeCallTyped {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name} {signature : Name → Option ((Nat → Option Name) × Name)}
    {d : LetDecl .impure} {s s' : Runtime.State} {v : Runtime.Value}
    (hd : callTyped layouts types signature d = true)
    (hcalls : ∀ function argType resultType, signature function = some (argType, resultType) →
      CallTyped layouts fields R function argType resultType)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsAbove layouts fields types above s) :
    DeepsAbove layouts fields types above (s'.write d.fvarId v) := by
  unfold callTyped at hd
  generalize hval : d.value = val at hd
  cases val
  case fap function args =>
    obtain ⟨⟨argType, resultType⟩, hsig, hok⟩ := (Option.any_eq_true _ _).mp hd
    obtain ⟨hargs, hsame⟩ := Bool.and_eq_true_iff.mp hok
    refine DeepsAbove.writeCall hval (fun values hevals hcall => ?_) hv h
    obtain ⟨hkept, hreads, hstep⟩ := hcalls _ _ _ hsig values s s' v hcall
    refine ⟨hkept, hreads, fun typed hheap hvars => ?_⟩
    obtain ⟨typed', hsub, hheap', hdeep⟩ :=
      hstep typed hheap fun _ _ _ hfield hget => hvars.ofArgsTyped hargs hevals hfield hget
    refine ⟨typed', hsub, hheap', fun y typeName hmem hy => ?_⟩
    have hy' := List.all_eq_true.mp hsame _ hmem
    simp only [hy, bne_self_eq_false, Bool.false_or] at hy'
    obtain rfl := beq_iff_eq.mp hy'
    exact hdeep
  all_goals simp at hd

/-- `letDeepsTyped ctors layouts fields types d`: the decidable check of the write of a `let` at
`DeepsHold`: `d` is an object projection that `projectionTyped` accepts, a constructor that
`ctorFieldsTyped` accepts, or an object projection whose variable has no type in `types`. -/
def letDeepsTyped (ctors : Name → Nat) (layouts : Name → Nat → Option CtorInfo)
    (fields : Name → Nat → Nat → Option Name) (types : List (FVarId × Name))
    (d : LetDecl .impure) : Bool :=
  projectionTyped ctors fields types d || ctorFieldsTyped layouts fields types d ||
    match d.value with
    | .oproj .. => types.all fun entry => entry.1.name != d.fvarId.name
    | _ => false

/-- **The write of a checked `let` keeps `DeepsAbove`**: where every type has fewer constructors
than `ctors` gives, the write of a `let` that `letDeepsTyped` accepts keeps `DeepsAbove`
(`DeepsAbove.writeProjectionTyped`, `DeepsAbove.writeCtor`, and `DeepsAbove.writeUntyped` at an
object projection, which keeps the state). For every `let` and every state. -/
theorem DeepsAbove.writeLet {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {above : Address → Option Name}
    {ctors : Name → Nat} {d : LetDecl .impure} {s s' : Runtime.State} {v : Runtime.Value}
    (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName)
    (hd : letDeepsTyped ctors layouts fields types d = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsAbove layouts fields types above s) :
    DeepsAbove layouts fields types above (s'.write d.fvarId v) := by
  unfold letDeepsTyped at hd
  rcases (Bool.or_eq_true _ _).mp hd with hd | hd
  · rcases (Bool.or_eq_true _ _).mp hd with hd | hd
    · exact DeepsAbove.writeProjectionTyped hctors hd hv h
    · exact DeepsAbove.writeCtor hd hv h
  generalize hval : d.value = val at hd hv
  cases val
  case oproj index base _ =>
    obtain ⟨object, -, hproj⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).1 hv
    have hproj : ObjectProjection index object s s' v := hproj
    obtain rfl := ObjectProjection.preservesState hproj
    exact DeepsAbove.writeUntyped hd (CellsKept.refl _) (fun _ => rfl) h
  all_goals simp at hd

/-- `DeepsAbove.writeLet` at no base typing (`DeepsHold.above`, `DeepsAbove.deepsHold`). -/
theorem DeepsHold.writeLet {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {fields : Name → Nat → Nat → Option Name} {types : List (FVarId × Name)}
    {ctors : Name → Nat} {d : LetDecl .impure} {s s' : Runtime.State} {v : Runtime.Value}
    (hctors : ∀ typeName tag info, layouts typeName tag = some info → tag < ctors typeName)
    (hd : letDeepsTyped ctors layouts fields types d = true)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (h : DeepsHold layouts fields types s) :
    DeepsHold layouts fields types (s'.write d.fvarId v) :=
  (DeepsAbove.writeLet hctors hd hv h.above).deepsHold

end CertiLean.Source.Ownership.Invariant
