/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Closed
public import CertiLean.Source.EraseRC
public import CertiLean.Source.Model
public import CertiLean.Source.Ownership.CasesLayout

/-!
# Steps that keep the layouts

`LayoutsHold.kept` (module `CasesLayout`) keeps the layouts of typed variables through a step
that keeps the layouts (`LayoutsKept`). This module shows, for every program, which steps of the
impure LCNF in the source model with ghost reference counts do:

* `LayoutsKept.ofHeap`, `LayoutsKept.insert`, `LayoutsKept.allocate`,
  `LayoutsKept.replaceObject`: a state with the same heap, a heap with one cell stored at a new
  address or over a cell of the same shape, an allocation, and a replacement of a cell by one of
  its shape.
* `LayoutsKept.constructorAllocation`, `LayoutsKept.objectSet`, `LayoutsKept.usizeSet`,
  `LayoutsKept.scalarSet`: a constructor, and the object, word and byte stores, which keep the
  tag and the field counts of the cell they change. A tag change (`setTag`) does not.
* `Primitives.Keeps primitives rel`: the primitive transitions are steps of a relation `rel`
  (`Primitives.Keeps.mono`: of every relation that `rel` implies); `prims_keeps`: those of the
  source model are steps of every relation that holds from a state to itself and to its
  allocations. `Primitives.KeepsLayouts`, `prims_keepsLayouts`: its instance at `LayoutsKept`.
* `Increment.keeps`, `DecrementNonfinal.keeps`: a reference count increment and a decrement that
  frees nothing are steps of every relation that holds from a state to itself and to a change of
  a reference count; `LayoutsKept.increment`, `LayoutsKept.decrementNonfinal`: their instances at
  `LayoutsKept`. `Model.Prim.keeps`: every modeled extern of the source model
  (`Model.Prim`) is a step of every relation that holds from a state to itself, to its
  allocations and to a change of a reference count, and composes; `LayoutsKept.prim`: its
  instance at `LayoutsKept`.
* `evalLet_keeps`: every `let` is a step of every relation that holds from a state to itself and
  along every constructor allocation, under primitives whose transitions are steps of it, when
  its call is one. `evalLet_layoutsKept`: its instance at `LayoutsKept`.
* `untyped types x`: a decidable check that `x` is not a variable of `types`;
  `LayoutsHold.write`: a write of such a variable keeps `LayoutsHold`. `bindParams_untyped`: every
  condition of states that such writes keep survives the binding of such parameters;
  `LayoutsHold.bindParams` is its instance at `LayoutsHold`.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- A state with the heap of `state` and a next address that is not smaller keeps the layouts:
a write of a variable, and every step that leaves the heap alone. -/
theorem LayoutsKept.ofHeap {state state' : Runtime.State} (hheap : state'.heap = state.heap)
    (hnext : state.next ≤ state'.next) : LayoutsKept state state' :=
  ⟨hnext, fun _ _ object' hlookup' =>
    ⟨object', hheap ▸ hlookup', ShapeKept.refl object'⟩⟩

/-- A heap with one cell `object` stored at `address` keeps the layouts when `address` is not
below the old next address, or holds there a cell of the shape of `object`. -/
theorem LayoutsKept.insert {state state' : Runtime.State} {address : Address}
    {object : HeapObject} (hheap : state'.heap = state.heap.insert address object)
    (hnext : state.next ≤ state'.next)
    (hold : address < state.next → ∃ old, state.heap address = some old ∧ ShapeKept old object) :
    LayoutsKept state state' := by
  refine ⟨hnext, fun address' hlt object' hlookup' => ?_⟩
  rw [hheap] at hlookup'
  by_cases haddress : address' = address
  · subst haddress
    rw [Heap.insert_self] at hlookup'
    cases hlookup'
    exact hold hlt
  · rw [Heap.insert_other _ _ _ _ haddress] at hlookup'
    exact ⟨object', hlookup', ShapeKept.refl object'⟩

/-- An allocation keeps the layouts: it stores its cell at the old next address. -/
theorem LayoutsKept.allocate (state : Runtime.State) (object : HeapObject) :
    LayoutsKept state (state.allocate object).1 :=
  LayoutsKept.insert rfl (Nat.le_succ _) fun hlt => absurd hlt (Nat.lt_irrefl _)

/-- A replacement of a present cell by a cell of its shape keeps the layouts. -/
theorem LayoutsKept.replaceObject {state : Runtime.State} {address : Address}
    {object object' : HeapObject} (hlookup : state.heap address = some object)
    (hshape : ShapeKept object object') :
    LayoutsKept state (state.replaceObject address object') :=
  LayoutsKept.insert rfl (Nat.le_refl _) fun _ => ⟨object, hlookup, hshape⟩

/-- A constructor keeps the layouts: it allocates a cell, or keeps the state for a scalar
constructor. -/
theorem LayoutsKept.constructorAllocation {state state' : Runtime.State} {info : CtorInfo}
    {fields : List Runtime.Value} {result : Runtime.Value}
    (halloc : ConstructorAllocation info fields state state' result) :
    LayoutsKept state state' := by
  have heq : (state.constructorAllocation info fields).1 = state' :=
    congrArg Prod.fst (ConstructorAllocation.iff_constructorAllocation_eq.mp halloc)
  subst heq
  unfold State.constructorAllocation
  split
  · exact LayoutsKept.refl state
  · exact LayoutsKept.allocate state _

/-- An object store into a cell keeps its shape. -/
theorem ShapeKept.withObjectField (object : HeapObject) (index : Nat) (value : Runtime.Value) :
    ShapeKept object (object.withObjectField index value) := by
  rcases object with ⟨header, payload⟩
  cases payload with
  | constructor =>
      exact ⟨rfl, fun _ _ _ h => by
        cases h
        exact ⟨_, _, _, rfl, List.length_set .., rfl, rfl⟩⟩
  | _ => exact ShapeKept.refl _

/-- A word store into a cell keeps its shape. -/
theorem ShapeKept.withUSizeField (object : HeapObject) (index : Nat) (value : UInt64) :
    ShapeKept object (object.withUSizeField index value) := by
  rcases object with ⟨header, payload⟩
  cases payload with
  | constructor =>
      exact ⟨rfl, fun _ _ _ h => by
        cases h
        exact ⟨_, _, _, rfl, rfl, List.length_set .., rfl⟩⟩
  | _ => exact ShapeKept.refl _

/-- A byte store into the scalar bytes of a cell, within their bounds, keeps its shape. -/
theorem ShapeKept.withScalarBytes (object : HeapObject) (offset : Nat) (bytes : List UInt8)
    (hbound : ∀ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes →
        offset + bytes.length ≤ scalarBytes.length) :
    ShapeKept object (object.withScalarBytes offset bytes) := by
  rcases object with ⟨header, payload⟩
  cases payload with
  | constructor o u b =>
      exact ⟨rfl, fun _ _ _ h => by
        cases h
        exact ⟨_, _, _, rfl, rfl, rfl, List.length_replaceRange _ _ _ (hbound o u b rfl)⟩⟩
  | _ => exact ShapeKept.refl _

/-- An object store keeps the layouts: it keeps the tag and the field counts of the cell. -/
theorem LayoutsKept.objectSet {state state' : Runtime.State} {target value : Runtime.Value}
    {index : Nat} (hset : ObjectSet target index value state state') :
    LayoutsKept state state' := by
  cases hset with
  | constructor hlookup _ _ _ =>
      exact LayoutsKept.replaceObject hlookup (ShapeKept.withObjectField ..)

/-- A word store keeps the layouts: it keeps the tag and the field counts of the cell. -/
theorem LayoutsKept.usizeSet {state state' : Runtime.State} {target value : Runtime.Value}
    {index : Nat} (hset : USizeSet target index value state state') :
    LayoutsKept state state' := by
  cases hset with
  | constructor hlookup _ _ _ =>
      exact LayoutsKept.replaceObject hlookup (ShapeKept.withUSizeField ..)

/-- A byte store keeps the layouts: it keeps the tag and the field counts of the cell. -/
theorem LayoutsKept.scalarSet {byteOrder : ByteOrder} {state state' : Runtime.State}
    {target value : Runtime.Value} {index offset : Nat} {type : Expr}
    (hset : ScalarSet byteOrder target index offset value type state state') :
    LayoutsKept state state' := by
  cases hset with
  | constructor hlookup hpayload _ _ _ hbound =>
      refine LayoutsKept.replaceObject hlookup (ShapeKept.withScalarBytes _ _ _ ?_)
      intro _ _ _ h
      rw [hpayload] at h
      cases h
      exact hbound

/-- `primitives.Keeps rel`: the primitive transitions of a `let` besides the calls (which the call
relation replaces) and the reference effects (which `ghostRC` replaces by the identity) are steps
of `rel`: literals, partial and closure applications, `reset`, `reuse`, boxing and unboxing. -/
structure _root_.CertiLean.Runtime.Primitives.Keeps (primitives : Primitives)
    (rel : Runtime.State → Runtime.State → Prop) : Prop where
  literal : ∀ {literal : LitValue} {state state' : Runtime.State} {value : Runtime.Value},
    primitives.literal literal state state' value → rel state state'
  partialApply : ∀ {function : Name} {values : List Runtime.Value}
    {state state' : Runtime.State} {value : Runtime.Value},
    primitives.partialApply function values state state' value → rel state state'
  applyClosure : ∀ {closure : Runtime.Value} {values : List Runtime.Value}
    {state state' : Runtime.State} {value : Runtime.Value},
    primitives.applyClosure closure values state state' value → rel state state'
  reset : ∀ {fields : Nat} {object : Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.reset fields object state state' value → rel state state'
  reuse : ∀ {object : Runtime.Value} {info : CtorInfo} {header : Bool}
    {values : List Runtime.Value} {state state' : Runtime.State} {value : Runtime.Value},
    primitives.reuse object info header values state state' value → rel state state'
  box : ∀ {type : Expr} {input : Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.box type input state state' value → rel state state'
  unbox : ∀ {type : Expr} {input : Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.unbox type input state state' value → rel state state'

/-- Primitives whose transitions are steps of `rel` make them steps of every relation that `rel`
implies. For every primitives and every two relations. -/
theorem _root_.CertiLean.Runtime.Primitives.Keeps.mono {primitives : Primitives}
    {rel rel' : Runtime.State → Runtime.State → Prop} (h : primitives.Keeps rel)
    (himp : ∀ state state', rel state state' → rel' state state') : primitives.Keeps rel' where
  literal hs := himp _ _ (h.literal hs)
  partialApply hs := himp _ _ (h.partialApply hs)
  applyClosure hs := himp _ _ (h.applyClosure hs)
  reset hs := himp _ _ (h.reset hs)
  reuse hs := himp _ _ (h.reuse hs)
  box hs := himp _ _ (h.box hs)
  unbox hs := himp _ _ (h.unbox hs)

/-- The primitive transitions of a `let` besides the calls and the reference effects keep the
layouts: `Primitives.Keeps` at `LayoutsKept`. -/
def _root_.CertiLean.Runtime.Primitives.KeepsLayouts (primitives : Primitives) : Prop :=
  primitives.Keeps LayoutsKept

/-- **The primitives of the source model are steps of every relation that holds from a state to
itself and to each of its allocations**: a literal keeps the state or allocates a big number or a
string; boxing keeps the state or allocates; unboxing keeps the state; and the partial and closure
applications, `reset` and `reuse` have no step. For every such relation. -/
theorem prims_keeps {rel : Runtime.State → Runtime.State → Prop}
    (hrefl : ∀ state, rel state state)
    (hallocate : ∀ state object, rel state (state.allocate object).1) : Model.prims.Keeps rel where
  literal h := by
    cases h with
    | natMPZ _ => exact hallocate _ _
    | string => exact hallocate _ _
    | _ => exact hrefl _
  partialApply h := h.elim
  applyClosure h := h.elim
  reset h := h.elim
  reuse h := h.elim
  box h := by
    cases h
    all_goals first
      | exact hrefl _
      | exact hallocate _ _
  unbox h := by cases h <;> exact hrefl _

/-- The primitives of the source model keep the layouts (`prims_keeps` at `LayoutsKept`). -/
theorem prims_keepsLayouts : Model.prims.KeepsLayouts :=
  prims_keeps LayoutsKept.refl LayoutsKept.allocate

/-- **A reference count increment (`lean_inc`) is a step of every relation that holds from a state
to itself and to a change of the reference count of a present cell**: it changes the count of a
cell only. For every such relation. -/
theorem _root_.CertiLean.Runtime.Increment.keeps {rel : Runtime.State → Runtime.State → Prop}
    (hrefl : ∀ state, rel state state)
    (hrefs : ∀ {state address object} references, state.heap address = some object →
      rel state (state.replaceObject address (object.withReferences references)))
    {state state' : Runtime.State} {value : Runtime.Value} {count : Nat} {check persistent : Bool}
    (hinc : Increment value count check persistent state state') : rel state state' := by
  cases hinc with
  | persistent => exact hrefl _
  | taggedChecked => exact hrefl _
  | heap hlookup => exact hrefs _ hlookup

/-- **A reference count decrement that frees nothing is a step of every relation that holds from
a state to itself and to a change of the reference count of a present cell**: it changes the
count of a cell only. For every such relation. -/
theorem _root_.CertiLean.Runtime.DecrementNonfinal.keeps
    {rel : Runtime.State → Runtime.State → Prop} (hrefl : ∀ state, rel state state)
    (hrefs : ∀ {state address object} references, state.heap address = some object →
      rel state (state.replaceObject address (object.withReferences references)))
    {state state' : Runtime.State} {value : Runtime.Value} {check persistent : Bool}
    {known : Option Nat} (hdec : DecrementNonfinal value check persistent known state state') :
    rel state state' := by
  cases hdec with
  | persistent => exact hrefl _
  | taggedChecked => exact hrefl _
  | heap hlookup _ => exact hrefs _ hlookup

/-- A reference count increment (`lean_inc`) keeps the layouts (`Increment.keeps` at
`LayoutsKept`). -/
theorem LayoutsKept.increment {state state' : Runtime.State} {value : Runtime.Value}
    {count : Nat} {check persistent : Bool}
    (hinc : Increment value count check persistent state state') : LayoutsKept state state' :=
  hinc.keeps LayoutsKept.refl fun _ hlookup => LayoutsKept.replaceObject hlookup (ShapeKept.refl _)

/-- A reference count decrement that frees nothing keeps the layouts (`DecrementNonfinal.keeps`
at `LayoutsKept`). -/
theorem LayoutsKept.decrementNonfinal {state state' : Runtime.State} {value : Runtime.Value}
    {check persistent : Bool} {known : Option Nat}
    (hdec : DecrementNonfinal value check persistent known state state') :
    LayoutsKept state state' :=
  hdec.keeps LayoutsKept.refl fun _ hlookup => LayoutsKept.replaceObject hlookup (ShapeKept.refl _)

/-- **The modeled externs of the source model are steps of every relation that holds from a state
to itself, to its allocations and to a change of the reference count of a present cell, and
composes** (`Model.Prim`, the calls of `Model.prims`): each keeps the state, builds a literal or
one MPZ object, or changes reference counts without freeing. For every such relation. -/
theorem _root_.CertiLean.Source.Model.Prim.keeps {rel : Runtime.State → Runtime.State → Prop}
    (hrefl : ∀ state, rel state state)
    (htrans : ∀ {state state' state''}, rel state state' → rel state' state'' →
      rel state state'')
    (hallocate : ∀ state object, rel state (state.allocate object).1)
    (hrefs : ∀ {state address object} references, state.heap address = some object →
      rel state (state.replaceObject address (object.withReferences references)))
    {function : Name} {values : List Runtime.Value} {state state' : Runtime.State}
    {result : Runtime.Value} (hcall : Model.Prim function values state state' result) :
    rel state state' := by
  induction hcall with
  | natAdd _ _ hr | natSub _ _ hr | natMul _ _ hr | natDiv _ _ hr | natLand _ _ hr | natLor _ _ hr
  | natXor _ _ hr =>
      exact (prims_keeps hrefl hallocate).literal hr
  | intOfNat _ hr =>
      unfold Model.IntOfNatResult at hr
      rcases hr with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩
      · exact hrefl _
      · exact hallocate _ _
  | intArith _ _ hr =>
      unfold Model.IntOp.Result at hr
      split at hr
      · exact hr.2.keeps hrefl hrefs
      · unfold Model.IntResult at hr
        rcases hr with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact hrefl _
        · exact hallocate _ _
  | cAlias _ _ _ ih => exact ih
  | natMod _ _ hr =>
      unfold Model.NatModResult at hr
      split at hr
      · exact hr.2.keeps hrefl hrefs
      · exact (prims_keeps hrefl hallocate).literal hr
  | intNatAbs _ hk hr =>
      refine htrans ?_ ((prims_keeps hrefl hallocate).literal hr)
      unfold Model.NatAbsKept at hk
      split at hk
      · split at hk
        · obtain ⟨_, hi, hd⟩ := hk
          exact htrans (hi.keeps hrefl hrefs) (hd.keeps hrefl hrefs)
        · exact hk ▸ hrefl _
      · exact hk ▸ hrefl _
  | natShiftRight _ _ _ hr => exact (prims_keeps hrefl hallocate).literal hr
  | _ => exact hrefl _

/-- The modeled externs of the source model (`Model.Prim`, the calls of `Model.prims`) keep the
layouts: `Model.Prim.keeps` at `LayoutsKept`. -/
theorem LayoutsKept.prim {function : Name} {values : List Runtime.Value}
    {state state' : Runtime.State} {result : Runtime.Value}
    (hcall : Model.Prim function values state state' result) : LayoutsKept state state' :=
  hcall.keeps LayoutsKept.refl LayoutsKept.trans LayoutsKept.allocate
    fun _ hlookup => LayoutsKept.replaceObject hlookup (ShapeKept.refl _)

/-- **A `let` is a step of every relation that holds from a state to itself and along every
constructor allocation**, under primitives whose transitions are steps of it
(`Primitives.Keeps`), when a full application of it is a call of `R` that is one: the
projections and `isShared` keep the state, and a constructor allocates or keeps the state. For
every program, every `let` and every such relation. -/
theorem evalLet_keeps {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {rel : Runtime.State → Runtime.State → Prop}
    (hrefl : ∀ state, rel state state)
    (hctor : ∀ {info : CtorInfo} {fields : List Runtime.Value} {state state' : Runtime.State}
      {result : Runtime.Value}, ConstructorAllocation info fields state state' result →
        rel state state')
    (hprims : primitives.Keeps rel)
    {state state' : (Source.withCall (ghostRC (model primitives)) R).State} {ty : Expr}
    {value : LetValue .impure} {result : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hcalls : ∀ f args, value = .fap f args → ∀ (values : List Runtime.Value)
      (s' : Runtime.State) (v : Runtime.Value),
      EvalArgs (Source.withCall (ghostRC (model primitives)) R) state args.toList values →
      R f values state s' v → rel state s')
    (h : EvalLet (Source.withCall (ghostRC (model primitives)) R) state ty value state' result) :
    rel state state' := by
  cases h with
  | literal h => exact hprims.literal h
  | erased => exact hrefl _
  | closureApply _ _ h => exact hprims.applyClosure h
  | constructor _ h => exact hctor h
  | objectProjection _ h => exact (ObjectProjection.preservesState h).symm ▸ hrefl _
  | usizeProjection _ h =>
      cases h
      exact hrefl _
  | scalarProjection _ h =>
      cases h
      exact hrefl _
  | fullApply hev h => exact hcalls _ _ rfl _ _ _ hev h
  | partialApply _ h => exact hprims.partialApply h
  | reset _ h => exact hprims.reset h
  | reuse _ _ h => exact hprims.reuse h
  | box _ h => exact hprims.box h
  | unbox _ h => exact hprims.unbox h
  | isShared _ h => exact (IsShared.preservesState h).symm ▸ hrefl _

/-- A `let` keeps the layouts under primitives that keep them, when a full application of it is a
call of `R` that keeps them (`evalLet_keeps` at `LayoutsKept`). For every program and every
`let`. -/
theorem evalLet_layoutsKept {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} (hprims : primitives.KeepsLayouts)
    {state state' : (Source.withCall (ghostRC (model primitives)) R).State} {ty : Expr}
    {value : LetValue .impure} {result : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hcalls : ∀ f args, value = .fap f args → ∀ (values : List Runtime.Value)
      (s' : Runtime.State) (v : Runtime.Value),
      EvalArgs (Source.withCall (ghostRC (model primitives)) R) state args.toList values →
      R f values state s' v → LayoutsKept state s')
    (h : EvalLet (Source.withCall (ghostRC (model primitives)) R) state ty value state' result) :
    LayoutsKept state state' :=
  evalLet_keeps LayoutsKept.refl LayoutsKept.constructorAllocation hprims hcalls h

/-- `untyped types x`: `x` is not a variable of `types` (no entry has the name of `x`). -/
def untyped (types : List (FVarId × Name)) (x : FVarId) : Bool :=
  types.all fun entry => entry.1.name != x.name

/-- A write of a variable that `untyped` accepts keeps `LayoutsHold`: it keeps the heap, the next
address and the value of every variable of `types`. -/
theorem LayoutsHold.write {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {state : Runtime.State} {x : FVarId} {value : Runtime.Value}
    (hx : untyped types x = true) (h : LayoutsHold layouts types state) :
    LayoutsHold layouts types (state.write x value) :=
  LayoutsHold.kept (state := state) (LayoutsKept.ofHeap rfl (Nat.le_refl _))
    (fun y typeName hmem => State.read_write_of_name_ne _ _ _ _ (by
      have := List.all_eq_true.mp hx _ hmem
      simpa using this)) h

/-- **A condition of states survives the binding of parameters that `untyped` accepts** when the
write of every variable that `untyped` accepts keeps it. For every condition, every parameters
and every values. -/
theorem bindParams_untyped {types : List (FVarId × Name)} {primitives : Primitives}
    {Inv : Runtime.State → Prop}
    (hwrite : ∀ {state : Runtime.State} {x : FVarId} {value : Runtime.Value},
      untyped types x = true → Inv state → Inv (state.write x value)) :
    ∀ {params : List (Param .impure)} {values : List Runtime.Value} {state bound : Runtime.State},
      params.all (fun param => untyped types param.fvarId) = true →
      CertiLean.bindParams (ghostRC (model primitives)) params values state = some bound →
      Inv state → Inv bound
  | [], [], _, _, _, hbind, h => by
      simp only [CertiLean.bindParams] at hbind
      exact Option.some.inj hbind ▸ h
  | _ :: _, _ :: _, _, _, hall, hbind, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [CertiLean.bindParams] at hbind
      exact bindParams_untyped hwrite hall.2 hbind (hwrite hall.1 h)
  | [], _ :: _, _, _, _, hbind, _ => by simp [CertiLean.bindParams] at hbind
  | _ :: _, [], _, _, _, hbind, _ => by simp [CertiLean.bindParams] at hbind

/-- The binding of parameters that `untyped` accepts keeps `LayoutsHold` (`bindParams_untyped`
at `LayoutsHold.write`). -/
theorem LayoutsHold.bindParams {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {primitives : Primitives} :
    ∀ {params : List (Param .impure)} {values : List Runtime.Value} {state bound : Runtime.State},
      params.all (fun param => untyped types param.fvarId) = true →
      CertiLean.bindParams (ghostRC (model primitives)) params values state = some bound →
      LayoutsHold layouts types state → LayoutsHold layouts types bound :=
  bindParams_untyped fun hx h => LayoutsHold.write hx h

end CertiLean.Source.Ownership.Invariant
