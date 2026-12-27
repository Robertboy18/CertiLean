/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Enter

import all CertiLean.Runtime.Box

/-!
# Object fields of the heap

An object projection `oproj` reads an object field of a constructor cell. Its value fits a type of
an object kind that is not definite (`tobj`) when every object field of every constructor cell of
the heap is an object, as `HeapObject.Valid` asks of a valid cell. This module states that
condition and shows, for every program, that every step of a `let` and every heap operation of the
impure LCNF keeps it:

* `FieldsObjects state`: every object field of a constructor cell of `state` is an object;
  `FieldsObjects.objectProjection`: an object projection then reads a value that fits `tobj`.
* `FieldsObjects.ofHeap`, `FieldsObjects.bindParams`, `FieldsObjects.insert`: a state with the
  same heap, the binding of parameters, and a state whose heap stores at one address a cell whose
  object fields are objects, keep it.
* `FieldsObjects.constructorAllocation`, `FieldsObjects.objectSet`, `FieldsObjects.setTag`,
  `FieldsObjects.usizeSet`, `FieldsObjects.scalarSet`: a constructor at object fields, an object
  store (which stores objects only), a tag change and the word and byte stores keep it.
* `Primitives.KeepsFields`, `prims_keepsFields`: the primitive transitions that keep it, among them
  `reuse` at object fields; those of the source model.
* `FieldsObjects.increment`, `FieldsObjects.decrementNonfinal`, `FieldsObjects.prim`: a reference
  count increment, a decrement that frees nothing, and every modeled extern of the source model
  (`Model.Prim`) keep it.
* `fieldArgs`, `objectArgs`, `objectArgs_values`: the arguments that a `let` value stores as object
  fields (of a constructor or a `reuse`), and a decidable check that each is erased or a typed
  variable of an object kind (`VarsTyped`), which gives objects.
* `evalLet_fieldsObjects`: a `let` whose stored arguments evaluate to objects keeps it, under
  primitives that keep it, when its call keeps it.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `FieldsObjects state`: every object field of every constructor cell of the heap of `state` is
an object (`allObjectValues`), as `HeapObject.Valid` asks of a valid cell. -/
def FieldsObjects (state : Runtime.State) : Prop :=
  ∀ address object objectFields usizeFields scalarBytes, state.heap address = some object →
    object.payload = .constructor objectFields usizeFields scalarBytes →
      allObjectValues objectFields

/-- An object projection in a state of `FieldsObjects` reads an object: a value that fits a type
of an object kind that is not definite (`ValueFits (some false)`). -/
theorem FieldsObjects.objectProjection {state state' : Runtime.State} {index : Nat}
    {object result : Runtime.Value} (h : FieldsObjects state)
    (hproj : ObjectProjection index object state state' result) :
    ValueFits (some false) result := by
  cases hproj with
  | constructor hlookup hpayload hfield =>
      exact ⟨h _ _ _ _ _ hlookup hpayload _ (List.mem_of_getElem? hfield), fun _ _ => rfl⟩

/-- A state with the heap of a state of `FieldsObjects` meets it: a write of a variable, and every
step that leaves the heap alone. -/
theorem FieldsObjects.ofHeap {state state' : Runtime.State} (h : FieldsObjects state)
    (hheap : state'.heap = state.heap) : FieldsObjects state' := by
  intro address object objectFields usizeFields scalarBytes hlookup
  rw [hheap] at hlookup
  exact h address object objectFields usizeFields scalarBytes hlookup

/-- Binding parameters keeps `FieldsObjects`: a write of a variable keeps the heap. -/
theorem FieldsObjects.bindParams {primitives : Primitives} :
    ∀ {params : List (Param .impure)} {values : List Runtime.Value} {state bound : Runtime.State},
      FieldsObjects state →
      CertiLean.bindParams (ghostRC (model primitives)) params values state = some bound →
      FieldsObjects bound
  | [], [], _, _, h, hbind => by
      simp only [CertiLean.bindParams] at hbind
      exact Option.some.inj hbind ▸ h
  | _ :: _, _ :: _, _, _, h, hbind => by
      simp only [CertiLean.bindParams] at hbind
      refine FieldsObjects.bindParams ?_ hbind
      exact h.ofHeap rfl
  | [], _ :: _, _, _, _, hbind => by simp [CertiLean.bindParams] at hbind
  | _ :: _, [], _, _, _, hbind => by simp [CertiLean.bindParams] at hbind

/-- A state whose heap is that of a state of `FieldsObjects` with a cell `object` stored at one
address meets it when the object fields of `object` are objects: an allocation or a replacement
of a cell. -/
theorem FieldsObjects.insert {state state' : Runtime.State} {address : Address}
    {object : HeapObject} (h : FieldsObjects state)
    (hobject : ∀ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes →
        allObjectValues objectFields)
    (hheap : state'.heap = state.heap.insert address object) : FieldsObjects state' := by
  intro address' object' objectFields usizeFields scalarBytes hlookup hpayload
  rw [hheap] at hlookup
  by_cases haddress : address' = address
  · subst haddress
    rw [Heap.insert_self] at hlookup
    cases hlookup
    exact hobject _ _ _ hpayload
  · rw [Heap.insert_other _ _ _ _ haddress] at hlookup
    exact h _ _ _ _ _ hlookup hpayload

/-- A constructor at object fields keeps `FieldsObjects`: it allocates a cell with these fields,
or none for a scalar constructor. -/
theorem FieldsObjects.constructorAllocation {state state' : Runtime.State} {info : CtorInfo}
    {fields : List Runtime.Value} {result : Runtime.Value} (h : FieldsObjects state)
    (hfields : allObjectValues fields)
    (halloc : ConstructorAllocation info fields state state' result) : FieldsObjects state' := by
  have heq : (state.constructorAllocation info fields).1 = state' :=
    congrArg Prod.fst (ConstructorAllocation.iff_constructorAllocation_eq.mp halloc)
  subst heq
  unfold State.constructorAllocation
  split
  · exact h
  · exact h.insert (object := HeapObject.initialConstructor info fields)
      (fun _ _ _ hpayload => by cases hpayload; exact hfields) rfl

/-- An object store keeps `FieldsObjects`: it stores an object. -/
theorem FieldsObjects.objectSet {state state' : Runtime.State} {target value : Runtime.Value}
    {index : Nat} (h : FieldsObjects state) (hset : ObjectSet target index value state state') :
    FieldsObjects state' := by
  cases hset with
  | constructor hlookup hpayload _ hvalue =>
      refine h.insert (fun _ _ _ hpayload' => ?_) rfl
      simp only [HeapObject.withObjectField, hpayload] at hpayload'
      cases hpayload'
      exact allObjectValues_set _ _ _ (h _ _ _ _ _ hlookup hpayload) hvalue

/-- A tag change keeps `FieldsObjects`: it keeps the payload of the cell. -/
theorem FieldsObjects.setTag {state state' : Runtime.State} {target : Runtime.Value} {tag : Nat}
    (h : FieldsObjects state) (hset : SetTag target tag state state') : FieldsObjects state' := by
  cases hset with
  | constructor hlookup _ =>
      refine FieldsObjects.insert h ?_ (hheap := rfl)
      exact fun _ _ _ hpayload => h _ _ _ _ _ hlookup hpayload

/-- A word store keeps `FieldsObjects`: it keeps the object fields of the cell. -/
theorem FieldsObjects.usizeSet {state state' : Runtime.State} {target value : Runtime.Value}
    {index : Nat} (h : FieldsObjects state) (hset : USizeSet target index value state state') :
    FieldsObjects state' := by
  cases hset with
  | constructor hlookup hpayload _ _ =>
      refine h.insert (fun _ _ _ hpayload' => ?_) rfl
      simp only [HeapObject.withUSizeField, hpayload] at hpayload'
      cases hpayload'
      exact h _ _ _ _ _ hlookup hpayload

/-- A byte store keeps `FieldsObjects`: it keeps the object fields of the cell. -/
theorem FieldsObjects.scalarSet {byteOrder : ByteOrder} {state state' : Runtime.State}
    {target value : Runtime.Value} {index offset : Nat} {type : Expr} (h : FieldsObjects state)
    (hset : ScalarSet byteOrder target index offset value type state state') :
    FieldsObjects state' := by
  cases hset with
  | constructor hlookup hpayload _ _ _ _ =>
      refine h.insert (fun _ _ _ hpayload' => ?_) rfl
      simp only [HeapObject.withScalarBytes, hpayload] at hpayload'
      cases hpayload'
      exact h _ _ _ _ _ hlookup hpayload

/-- The primitive transitions of a `let` besides the calls (which the call relation replaces) and
the reference effects (which `ghostRC` replaces by the identity) keep `FieldsObjects`: literals,
partial and closure applications, `reset`, `reuse` at object fields, boxing and unboxing. -/
structure _root_.CertiLean.Runtime.Primitives.KeepsFields (primitives : Primitives) : Prop where
  literal : ∀ {literal : LitValue} {state state' : Runtime.State} {value : Runtime.Value},
    primitives.literal literal state state' value → FieldsObjects state → FieldsObjects state'
  partialApply : ∀ {function : Name} {values : List Runtime.Value}
    {state state' : Runtime.State} {value : Runtime.Value},
    primitives.partialApply function values state state' value → FieldsObjects state →
      FieldsObjects state'
  applyClosure : ∀ {closure : Runtime.Value} {values : List Runtime.Value}
    {state state' : Runtime.State} {value : Runtime.Value},
    primitives.applyClosure closure values state state' value → FieldsObjects state →
      FieldsObjects state'
  reset : ∀ {fields : Nat} {object : Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.reset fields object state state' value → FieldsObjects state →
      FieldsObjects state'
  reuse : ∀ {object : Runtime.Value} {info : CtorInfo} {header : Bool}
    {values : List Runtime.Value} {state state' : Runtime.State} {value : Runtime.Value},
    primitives.reuse object info header values state state' value → allObjectValues values →
      FieldsObjects state → FieldsObjects state'
  box : ∀ {type : Expr} {input : Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.box type input state state' value → FieldsObjects state → FieldsObjects state'
  unbox : ∀ {type : Expr} {input : Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value},
    primitives.unbox type input state state' value → FieldsObjects state → FieldsObjects state'

/-- The primitives of the source model keep `FieldsObjects`: a literal keeps the state or
allocates a big number or a string, which have no object fields; boxing keeps the state or
allocates a cell without object fields; unboxing keeps the state; and the partial and closure
applications, `reset` and `reuse` have no step. -/
theorem prims_keepsFields : Model.prims.KeepsFields where
  literal h hf := by
    cases h with
    | natMPZ _ => exact hf.insert (fun _ _ _ hpayload => by cases hpayload) rfl
    | string => exact hf.insert (fun _ _ _ hpayload => by cases hpayload) rfl
    | _ => exact hf
  partialApply h := h.elim
  applyClosure h := h.elim
  reset h := h.elim
  reuse h := h.elim
  box h hf := by
    cases h
    all_goals first
      | exact hf
      | exact hf.insert (fun _ _ _ hpayload => by cases hpayload; exact fun _ hv => by cases hv) rfl
  unbox h hf := by cases h <;> exact hf

/-- A reference count increment (`lean_inc`) keeps `FieldsObjects`: it keeps the payload of the
cell. -/
theorem FieldsObjects.increment {state state' : Runtime.State} {value : Runtime.Value}
    {count : Nat} {check persistent : Bool} (h : FieldsObjects state)
    (hinc : Increment value count check persistent state state') : FieldsObjects state' := by
  cases hinc with
  | persistent => exact h
  | taggedChecked => exact h
  | heap hlookup =>
      refine FieldsObjects.insert h ?_ (hheap := rfl)
      exact fun _ _ _ hpayload => h _ _ _ _ _ hlookup hpayload

/-- A reference count decrement that frees nothing keeps `FieldsObjects`: it keeps the payload of
the cell. -/
theorem FieldsObjects.decrementNonfinal {state state' : Runtime.State} {value : Runtime.Value}
    {check persistent : Bool} {known : Option Nat} (h : FieldsObjects state)
    (hdec : DecrementNonfinal value check persistent known state state') :
    FieldsObjects state' := by
  cases hdec with
  | persistent => exact h
  | taggedChecked => exact h
  | heap hlookup _ =>
      refine FieldsObjects.insert h ?_ (hheap := rfl)
      exact fun _ _ _ hpayload => h _ _ _ _ _ hlookup hpayload

/-- The modeled externs of the source model (`Model.Prim`, the calls of `Model.prims`) keep
`FieldsObjects`: each keeps the state, builds a literal or one MPZ object, or changes reference
counts without freeing. -/
theorem FieldsObjects.prim {function : Name} {values : List Runtime.Value}
    {state state' : Runtime.State} {result : Runtime.Value} (h : FieldsObjects state)
    (hcall : Model.Prim function values state state' result) : FieldsObjects state' := by
  revert h
  induction hcall with
  | natAdd _ _ hr | natSub _ _ hr | natMul _ _ hr | natDiv _ _ hr | natLand _ _ hr | natLor _ _ hr
  | natXor _ _ hr =>
      exact prims_keepsFields.literal hr
  | intOfNat _ hr =>
      intro h
      unfold Model.IntOfNatResult at hr
      rcases hr with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩
      · exact h
      · exact FieldsObjects.insert h (fun _ _ _ hpayload => by cases hpayload) (hheap := rfl)
  | intArith _ _ hr =>
      intro h
      unfold Model.IntOp.Result at hr
      split at hr
      · exact h.increment hr.2
      · unfold Model.IntResult at hr
        rcases hr with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact h
        · exact FieldsObjects.insert h (fun _ _ _ hpayload => by cases hpayload) (hheap := rfl)
  | cAlias _ _ _ ih => exact ih
  | natMod _ _ hr =>
      intro h
      unfold Model.NatModResult at hr
      split at hr
      · exact h.increment hr.2
      · exact prims_keepsFields.literal hr h
  | intNatAbs _ hk hr =>
      intro h
      refine prims_keepsFields.literal hr ?_
      unfold Model.NatAbsKept at hk
      split at hk
      · split at hk
        · obtain ⟨_, hinc, hdec⟩ := hk
          exact (h.increment hinc).decrementNonfinal hdec
        · exact hk ▸ h
      · exact hk ▸ h
  | natShiftRight _ _ _ hr => exact prims_keepsFields.literal hr
  | _ => exact id

/-- The arguments that a `let` value stores as object fields: those of a constructor and of a
`reuse`; no other value stores one. -/
def fieldArgs : LetValue .impure → List (Arg .impure)
  | .ctor _ args => args.toList
  | .reuse _ _ _ args => args.toList
  | _ => []

/-- `objectArgs vars args`: a decidable check that each argument is erased or a variable of `vars`
whose type has an object kind (`refType`). -/
def objectArgs (vars : List (FVarId × Expr)) (args : List (Arg .impure)) : Bool :=
  args.all fun
    | .erased => true
    | .fvar x => (vars.find? (·.1 == x)).any fun var => (refType var.2).isSome

/-- Arguments that `objectArgs` accepts, evaluated in a state where `vars` are typed variables
(`VarsTyped`), give objects. -/
theorem objectArgs_values {primitives : Primitives} {vars : List (FVarId × Expr)}
    {state : Runtime.State} (h : VarsTyped vars state) :
    ∀ {args : List (Arg .impure)} {values : List (ghostRC (model primitives)).Value},
      objectArgs vars args = true → EvalArgs (ghostRC (model primitives)) state args values →
        allObjectValues values
  | [], _, _, .nil => fun _ hv => by cases hv
  | arg :: args, _, hcheck, .cons harg hrest => by
      simp only [objectArgs, List.all_cons, Bool.and_eq_true] at hcheck
      intro value hvalue
      rcases List.mem_cons.mp hvalue with rfl | hvalue
      · cases arg with
        | erased =>
            rw [harg.erased_value]
            exact trivial
        | fvar x =>
            have hread := harg.fvar_read
            simp only [Option.any_eq_true] at hcheck
            obtain ⟨⟨y, ty⟩, hfind, hkind⟩ := hcheck.1
            have hkey : y = x := by simpa using List.find?_some hfind
            subst hkey
            obtain ⟨value', hread', htyped⟩ := h y ty (List.mem_of_find?_eq_some hfind)
            obtain rfl : value = value' := Option.some.inj (hread.symm.trans hread')
            revert htyped hkind
            cases refType ty with
            | none => intro hkind; cases hkind
            | some _ => exact fun _ htyped => htyped.1
        | type _ hpure => cases hpure
      · exact objectArgs_values h (args := args) (by simpa [objectArgs] using hcheck.2) hrest
          value hvalue

/-- A `let` keeps `FieldsObjects` under primitives that keep it, when the arguments it stores as
object fields (`fieldArgs`) evaluate to objects and a full application of it is a call of `R` that
keeps it: the projections and `isShared` keep the state, a constructor allocates at object fields
or keeps the state. For every program and every `let`. -/
theorem evalLet_fieldsObjects {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} (hprims : primitives.KeepsFields)
    {state state' : (Source.withCall (ghostRC (model primitives)) R).State} {ty : Expr}
    {value : LetValue .impure} {result : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hcalls : ∀ f args, value = .fap f args → ∀ (values : List Runtime.Value)
      (s' : Runtime.State) (v : Runtime.Value),
      EvalArgs (Source.withCall (ghostRC (model primitives)) R) state args.toList values →
      R f values state s' v → FieldsObjects state → FieldsObjects s')
    (hargs : ∀ values : List Runtime.Value,
      EvalArgs (Source.withCall (ghostRC (model primitives)) R) state (fieldArgs value) values →
        allObjectValues values)
    (h : EvalLet (Source.withCall (ghostRC (model primitives)) R) state ty value state' result)
    (hf : FieldsObjects state) : FieldsObjects state' := by
  cases h with
  | literal h => exact hprims.literal h hf
  | erased => exact hf
  | closureApply _ _ h => exact hprims.applyClosure h hf
  | constructor hev h => exact hf.constructorAllocation (hargs _ hev) h
  | objectProjection _ h => exact (ObjectProjection.preservesState h).symm ▸ hf
  | usizeProjection _ h =>
      cases h
      exact hf
  | scalarProjection _ h =>
      cases h
      exact hf
  | fullApply hev h => exact hcalls _ _ rfl _ _ _ hev h hf
  | partialApply _ h => exact hprims.partialApply h hf
  | reset _ h => exact hprims.reset h hf
  | reuse _ hev h => exact hprims.reuse h (hargs _ hev) hf
  | box _ h => exact hprims.box h hf
  | unbox _ h => exact hprims.unbox h hf
  | isShared _ h => exact (IsShared.preservesState h).symm ▸ hf

end CertiLean.Source.Ownership.Invariant
