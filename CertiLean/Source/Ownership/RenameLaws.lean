/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.DeadLocals
public import CertiLean.Source.Ownership.ReuseBody

import all CertiLean.Runtime.Box

/-!
# Renaming laws of the let primitives and of runs

Two states are related up to a renaming of heap addresses, in the style of a memory injection
(`State.RenamedOn`): the live locals of the right state are the renamed locals of the left one,
the right heap holds the renamed object at the renamed address of every kept address, the kept
addresses hold every address that a live local or a kept object reaches (`Value.SupportIn`,
`HeapObject.SupportIn`), the renaming is injective on them, and the allocations correspond.

* `Renames`, `Renames₁`: a step from renamed states with renamed arguments reaches a renamed
  state with the renamed result, for more kept addresses.
* `State.RenamedOn.write`, `State.RenamedOn.allocate`, `State.RenamedOn.replaceObject`: binding a
  local, allocating an object and replacing a kept object keep the relation.
* `ConstructorAllocation.renames`, `LiteralEvaluation.renames`, `BoxEvaluation.renames`,
  `UnboxEvaluation.renames`, `Increment.renames`, `DecrementNonfinal.renames`: the concrete
  steps rename.
* `Source.Model.Prim.renames`: every modeled extern renames, and with it every let primitive of
  `Source.Model.prims` (`Source.Model.prims_letRenaming`, `Primitives.LetRenaming`).
* `closurePartialApply.renames`, `Primitives.LetRenaming.withPartialApply`,
  `Primitives.LetRenaming.withConcreteReferenceEffects`: the concrete partial application and the
  concrete reference effects keep the laws.
* `State.RenamedOn.evalArgs`, `State.RenamedOn.evalLet`: in the logical model
  (`Source.Ownership.logicalModel`), arguments and let values that read only live locals evaluate
  in renamed states to the renamed values, given the laws of the let primitives;
  `State.RenamedOn.caseTag?_rename`: a renamed value has the same case tag.
* `State.RenamedOn.bindParams`, `State.RenamedOn.objectSet`: binding parameters and storing an
  object field keep the relation; with `State.RenamedOn.bindParams_live` the parameters become
  live.
* `State.RenamedOn.usizeSet`, `State.RenamedOn.scalarSet`, `State.RenamedOn.setTag`: the
  machine-word, scalar and tag stores keep it as well.
* `State.RenamedOn.write_live`, `State.RenamedOn.letStep`: a binding, and a let step of the
  logical model, make the bound local live.
* `Exec.rename`: a run of the logical model from a renamed state, of code that reads only live
  locals (`ReadsIn`), runs from the right state to the renamed result (`ExecResult.RenamedOn`), for
  every program, given the laws of the let primitives.
* `State.reuseMoved`, `State.RenamedOn.reuseMoved`: the state with its last allocation moved to
  an address `cell` below it, which the reuse of `cell` gives, is renamed by `reuseRename`, on
  every set of kept addresses without `cell` that is closed for the live locals and the kept
  objects. `State.reuseMoved_write`: a write commutes with the move.
* `RelOutside.reuse_moved`: under the premises of `RelOutside.reuse_allocate`, the moved logical
  state and the counted state after the stores into `cell` are related at the same addresses
  outside the names `dead` (`RelOutside`); `RelOutside.write` binds a local in both.
* `ownedAddressCount_map_reuseRename_of_ne`, `ownedAddressCount_map_reuseRename_cell`,
  `tokensOf_reuseMoved`: the owners of the renamed values and the tokens of the moved state.
* `Holds.reuse_moved`: `Holds` with the reuse cell and its token passes to the moved logical
  state and a counted state that holds the allocated object at the cell, with no reuse cells.
* `VarHolds.reuse_moved`, `Values.reuse_moved`, `Tracks.reuse_moved`: the checker's records pass
  as well when none of them points at anything in the cell and the renaming keeps the object
  fields outside the cell; `Allocation.objectFields_reuseRename` gives the latter after an
  allocation from a state with its children below `next`, and `Values.not_cell` gives the former
  when the origin of the reuse is the only variable that reads the cell and the checker state
  records no constructor of it and no field or slot of it.
* `Tracks.cell_reader`: when the frame holds the token of the cell and the counted object there has
  the count 1, a variable that reads the cell holds no token and is neither a scalar nor a
  constant. `Tracks.not_cell` gives the premise of `Tracks.reuse_moved` from it, with no condition
  on which variables read the cell: the records with no token that are neither scalars nor
  constants claim no constructor with fields, and no field or slot fact has such an origin,
  except for variables that do not read the cell.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- The heap addresses of `value` are in `kept`: two renamings that agree on `kept` rename
`value` alike. -/
def Value.SupportIn (kept : Address → Prop) (value : Value) : Prop :=
  ∀ rename₁ rename₂ : Address → Address, (∀ a, kept a → rename₁ a = rename₂ a) →
    value.rename rename₁ = value.rename rename₂

/-- The addresses of `object` are in `kept`, in the same sense. -/
def HeapObject.SupportIn (kept : Address → Prop) (object : HeapObject) : Prop :=
  ∀ rename₁ rename₂ : Address → Address, (∀ a, kept a → rename₁ a = rename₂ a) →
    object.rename rename₁ = object.rename rename₂

/-- Kept addresses of a value stay kept for a larger set. -/
theorem Value.SupportIn.mono {kept kept' : Address → Prop} {value : Value}
    (h : value.SupportIn kept) (hk : ∀ a, kept a → kept' a) : value.SupportIn kept' :=
  fun r₁ r₂ hr => h r₁ r₂ fun a ha => hr a (hk a ha)

/-- Kept addresses of an object stay kept for a larger set. -/
theorem HeapObject.SupportIn.mono {kept kept' : Address → Prop} {object : HeapObject}
    (h : object.SupportIn kept) (hk : ∀ a, kept a → kept' a) : object.SupportIn kept' :=
  fun r₁ r₂ hr => h r₁ r₂ fun a ha => hr a (hk a ha)

/-- A heap value at a kept address has kept addresses. -/
theorem Value.supportIn_heap {kept : Address → Prop} {a : Address} (h : kept a) :
    (Value.heap a).SupportIn kept :=
  fun _ _ hr => by simp [Value.rename, hr a h]

/-- `right` is `left` renamed by `rename`: on the live locals, and on the heap at the kept
addresses, which hold every address that a live local or a kept object reaches; `rename` is
injective on them and sends them below `right.next`, and the allocations correspond. -/
structure State.RenamedOn (rename : Address → Address) (kept : Address → Prop)
    (live : FVarId → Prop) (left right : State) : Prop where
  read_eq : ∀ y, live y → right.read y = (left.read y).map (Value.rename rename)
  read_support : ∀ y value, live y → left.read y = some value → value.SupportIn kept
  heap_eq : ∀ address, kept address →
    right.heap (rename address) = (left.heap address).map (HeapObject.rename rename)
  heap_support : ∀ address object, kept address → left.heap address = some object →
    object.SupportIn kept
  injective : ∀ a b, kept a → kept b → rename a = rename b → a = b
  kept_below : ∀ address, kept address → address < left.next
  image_below : ∀ address, kept address → rename address < right.next
  next_eq : ∀ k, rename (left.next + k) = right.next + k

/-- The relation on fewer live locals. -/
theorem State.RenamedOn.mono_live {rename : Address → Address} {kept : Address → Prop}
    {live live' : FVarId → Prop} {left right : State}
    (h : State.RenamedOn rename kept live left right) (hlive : ∀ y, live' y → live y) :
    State.RenamedOn rename kept live' left right where
  read_eq y hy := h.read_eq y (hlive y hy)
  read_support y value hy := h.read_support y value (hlive y hy)
  heap_eq := h.heap_eq
  heap_support := h.heap_support
  injective := h.injective
  kept_below := h.kept_below
  image_below := h.image_below
  next_eq := h.next_eq

/-- Binding a local to a value with kept addresses and to its renaming makes it live. -/
theorem State.RenamedOn.write_live {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right : State} (h : State.RenamedOn rename kept live left right)
    (fvarId : FVarId) {value : Value} (hvalue : value.SupportIn kept) :
    State.RenamedOn rename kept (fun y => y.name = fvarId.name ∨ live y) (left.write fvarId value)
      (right.write fvarId (value.rename rename)) where
  read_eq y hy := by
    rw [State.read_write, State.read_write]
    split
    · rfl
    · next hne => exact h.read_eq y (hy.resolve_left hne)
  read_support y v hy hv := by
    rw [State.read_write] at hv
    split at hv
    · cases hv
      exact hvalue
    · next hne => exact h.read_support y v (hy.resolve_left hne) hv
  heap_eq := h.heap_eq
  heap_support := h.heap_support
  injective := h.injective
  kept_below := h.kept_below
  image_below := h.image_below
  next_eq := h.next_eq

/-- Binding a local to a value with kept addresses and to its renaming. -/
theorem State.RenamedOn.write {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right : State} (h : State.RenamedOn rename kept live left right)
    (fvarId : FVarId) {value : Value} (hvalue : value.SupportIn kept) :
    State.RenamedOn rename kept live (left.write fvarId value)
      (right.write fvarId (value.rename rename)) :=
  (h.write_live fvarId hvalue).mono_live fun _ hy => Or.inr hy

/-- An allocation of an object with kept addresses and of its renaming: the new address is kept. -/
theorem State.RenamedOn.allocate {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right : State} (h : State.RenamedOn rename kept live left right)
    {object : HeapObject} (hobject : object.SupportIn kept) :
    State.RenamedOn rename (fun a => kept a ∨ a = left.next) live (left.allocate object).1
      (right.allocate (object.rename rename)).1 ∧
      (right.allocate (object.rename rename)).2 = (left.allocate object).2.rename rename := by
  have hnext : rename left.next = right.next := by simpa using h.next_eq 0
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact h.read_eq
  · exact fun y v hy hv => (h.read_support y v hy hv).mono fun a ha => Or.inl ha
  · intro a ha
    simp only [State.allocate, Heap.insert]
    rcases ha with ha | rfl
    · have hne : rename a ≠ right.next := Nat.ne_of_lt (h.image_below a ha)
      have hne' : a ≠ left.next := Nat.ne_of_lt (h.kept_below a ha)
      simp only [hne, hne', ↓reduceIte]
      exact h.heap_eq a ha
    · simp [hnext]
  · intro a o ha hlookup
    simp only [State.allocate, Heap.insert] at hlookup
    rcases ha with ha | rfl
    · have hne' : a ≠ left.next := Nat.ne_of_lt (h.kept_below a ha)
      simp only [hne', ↓reduceIte] at hlookup
      exact (h.heap_support a o ha hlookup).mono fun b hb => Or.inl hb
    · simp only [↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      exact hobject.mono fun b hb => Or.inl hb
  · intro a b ha hb hab
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact h.injective a b ha hb hab
    · exact absurd (hab.trans hnext) (Nat.ne_of_lt (h.image_below a ha))
    · exact absurd (hab.symm.trans hnext) (Nat.ne_of_lt (h.image_below b hb))
    · rfl
  · intro a ha
    show a < left.next + 1
    rcases ha with ha | rfl
    · exact Nat.lt_succ_of_lt (h.kept_below a ha)
    · exact Nat.lt_succ_self _
  · intro a ha
    show rename a < right.next + 1
    rcases ha with ha | rfl
    · exact Nat.lt_succ_of_lt (h.image_below a ha)
    · rw [hnext]; exact Nat.lt_succ_self _
  · intro k
    show rename (left.next + 1 + k) = right.next + 1 + k
    rw [Nat.add_assoc, Nat.add_assoc, h.next_eq (1 + k)]
  · simp [State.allocate, Value.rename, hnext]

/-- The renaming law of a state relation with arguments and a result value: from renamed states
and arguments with kept addresses, the step from the renamed state with the renamed arguments
reaches a renamed state with the renamed result, for more kept addresses. -/
def Renames (step : List Value → State → State → Value → Prop) : Prop :=
  ∀ ⦃rename : Address → Address⦄ ⦃kept : Address → Prop⦄ ⦃live : FVarId → Prop⦄
    ⦃left right left' : State⦄ ⦃values : List Value⦄ ⦃result : Value⦄,
    State.RenamedOn rename kept live left right → (∀ value ∈ values, value.SupportIn kept) →
    step values left left' result →
      ∃ right' kept', (∀ a, kept a → kept' a) ∧
        step (values.map (Value.rename rename)) right right' (result.rename rename) ∧
        State.RenamedOn rename kept' live left' right' ∧ result.SupportIn kept'

/-- A heap value with kept addresses has a kept address. -/
theorem Value.SupportIn.kept_of_heap {kept : Address → Prop} {a : Address}
    (h : (Value.heap a).SupportIn kept) : kept a := by
  classical
  refine Classical.byContradiction fun ha => ?_
  have := h id (fun b => if kept b then b else b + 1) (fun b hb => by simp [hb])
  simp [Value.rename, ha] at this

/-- A renamed state holds the renamed object of a kept address. -/
theorem State.RenamedOn.lookup {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right : State} (h : State.RenamedOn rename kept live left right)
    {a : Address} {object : HeapObject} (ha : kept a) (hlookup : left.heap a = some object) :
    right.heap (rename a) = some (object.rename rename) := by
  rw [h.heap_eq a ha, hlookup]
  rfl

/-- A field of a constructor with kept addresses has kept addresses. -/
theorem HeapObject.SupportIn.field {kept : Address → Prop} {object : HeapObject}
    {fields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8} {index : Nat}
    {value : Value} (h : object.SupportIn kept)
    (hpayload : object.payload = .constructor fields usizeFields scalarBytes)
    (hfield : fields[index]? = some value) : value.SupportIn kept := by
  intro r₁ r₂ hr
  have hobj := h r₁ r₂ hr
  simp only [HeapObject.rename, hpayload, Payload.rename, HeapObject.mk.injEq] at hobj
  have hfields := congrArg (fun fs : List Value => fs[index]?) (Payload.constructor.inj hobj.2).1
  simpa [List.getElem?_map, hfield] using hfields

/-- The renamed initial constructor object is the one of the renamed fields. -/
theorem HeapObject.initialConstructor_rename (rename : Address → Address)
    (info : Lean.Compiler.LCNF.CtorInfo) (fields : List Value) :
    (HeapObject.initialConstructor info fields).rename rename =
      HeapObject.initialConstructor info (fields.map (Value.rename rename)) := rfl

/-- The initial constructor object of fields with kept addresses has kept addresses. -/
theorem HeapObject.SupportIn.initialConstructor {kept : Address → Prop}
    (info : Lean.Compiler.LCNF.CtorInfo) {fields : List Value}
    (h : ∀ value ∈ fields, value.SupportIn kept) :
    (HeapObject.initialConstructor info fields).SupportIn kept := by
  intro r₁ r₂ hr
  rw [HeapObject.initialConstructor_rename, HeapObject.initialConstructor_rename,
    List.map_congr_left fun v hv => h v hv r₁ r₂ hr]

/-- A tagged value has no address. -/
theorem Value.SupportIn.tagged (kept : Address → Prop) (n : Nat) :
    (Value.tagged n).SupportIn kept := fun _ _ _ => rfl

/-- The concrete constructor allocation renames. -/
theorem ConstructorAllocation.renames (info : Lean.Compiler.LCNF.CtorInfo) :
    Renames (ConstructorAllocation info) := by
  intro rename kept live left right left' fields result hst hfields halloc
  unfold ConstructorAllocation at halloc ⊢
  by_cases hs : info.isScalar = true
  · simp only [hs, ↓reduceIte] at halloc ⊢
    obtain ⟨rfl, rfl⟩ := halloc
    exact ⟨right, kept, fun _ h => h, ⟨rfl, rfl⟩, hst, Value.SupportIn.tagged _ _⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, State.allocateConstructor] at halloc ⊢
    have h1 := (congrArg Prod.fst halloc).symm
    have h2 := (congrArg Prod.snd halloc).symm
    simp only at h1 h2
    subst h1 h2
    obtain ⟨hst', hresult⟩ := hst.allocate (HeapObject.SupportIn.initialConstructor info hfields)
    refine ⟨(right.allocate
        (HeapObject.rename rename (HeapObject.initialConstructor info fields))).fst,
      fun a => kept a ∨ a = left.next, fun a h => Or.inl h, ?_, hst',
      Value.supportIn_heap (Or.inr rfl)⟩
    rw [← hresult, ← HeapObject.initialConstructor_rename]

/-- An object whose renaming is itself has kept addresses for every `kept`. -/
theorem HeapObject.SupportIn.of_rename_eq {kept : Address → Prop} {object : HeapObject}
    (h : ∀ rename, object.rename rename = object) : object.SupportIn kept :=
  fun r₁ r₂ _ => (h r₁).trans (h r₂).symm

/-- An allocation of an object without addresses, in both states. -/
theorem State.RenamedOn.allocate_fixed {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right : State} (h : State.RenamedOn rename kept live left right)
    {object : HeapObject} (hfix : ∀ rename, object.rename rename = object) :
    State.RenamedOn rename (fun a => kept a ∨ a = left.next) live (left.allocate object).1
      (right.allocate object).1 ∧
      (right.allocate object).2 = (left.allocate object).2.rename rename := by
  have h' := h.allocate (HeapObject.SupportIn.of_rename_eq (kept := kept) hfix)
  rwa [hfix] at h'

/-- The concrete literal relation renames: a literal allocates only objects without addresses. -/
theorem LiteralEvaluation.renames (limits : RuntimeLimits)
    (literal : Lean.Compiler.LCNF.LitValue) :
    Renames (fun _ => LiteralEvaluation limits literal) := by
  intro rename kept live left right left' values result hst _ hlit
  cases hlit with
  | natImmediate hsmall =>
      exact ⟨right, kept, fun _ h => h, .natImmediate hsmall, hst, fun _ _ _ => rfl⟩
  | natMPZ hlarge =>
      rename_i v
      obtain ⟨hst', hres⟩ := hst.allocate_fixed (object := HeapObject.initialMPZ v) fun _ => rfl
      refine ⟨(right.allocate (HeapObject.initialMPZ v)).1, fun a => kept a ∨ a = left.next,
        fun _ h => Or.inl h, ?_, hst', Value.supportIn_heap (Or.inr rfl)⟩
      rw [← hres]
      exact .natMPZ hlarge
  | string =>
      rename_i text
      obtain ⟨hst', hres⟩ :=
        hst.allocate_fixed (object := HeapObject.initialString text) fun _ => rfl
      refine ⟨(right.allocate (HeapObject.initialString text)).1, fun a => kept a ∨ a = left.next,
        fun _ h => Or.inl h, ?_, hst', Value.supportIn_heap (Or.inr rfl)⟩
      rw [← hres]
      exact .string
  | uint8 | uint16 | uint32 | uint64 | usize =>
      exact ⟨right, kept, fun _ h => h, by constructor, hst, fun _ _ _ => rfl⟩

/-- The concrete boxing relation renames: boxing allocates only objects without addresses. -/
theorem BoxEvaluation.renames {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right left' : State} {byteOrder : ByteOrder} {type : Lean.Expr}
    {value result : Value} (hst : State.RenamedOn rename kept live left right)
    (hbox : BoxEvaluation byteOrder type value left left' result) :
    ∃ right' kept', (∀ a, kept a → kept' a) ∧
      BoxEvaluation byteOrder type (value.rename rename) right right' (result.rename rename) ∧
      State.RenamedOn rename kept' live left' right' ∧ result.SupportIn kept' := by
  cases hbox with
  | uint8 | uint16 | uint32 =>
      exact ⟨right, kept, fun _ h => h, by constructor, hst, fun _ _ _ => rfl⟩
  | uint64 =>
      rename_i v
      obtain ⟨hst', hres⟩ := hst.allocate_fixed
        (object := HeapObject.initialBoxedScalar byteOrder (.uint64 v)) fun _ => rfl
      refine ⟨_, fun a => kept a ∨ a = left.next, fun _ h => Or.inl h, ?_, hst',
        Value.supportIn_heap (Or.inr rfl)⟩
      rw [← hres]
      exact .uint64
  | usize =>
      rename_i v
      obtain ⟨hst', hres⟩ := hst.allocate_fixed
        (object := HeapObject.initialBoxedScalar byteOrder (.usize v)) fun _ => rfl
      refine ⟨_, fun a => kept a ∨ a = left.next, fun _ h => Or.inl h, ?_, hst',
        Value.supportIn_heap (Or.inr rfl)⟩
      rw [← hres]
      exact .usize
  | float =>
      rename_i v
      obtain ⟨hst', hres⟩ := hst.allocate_fixed
        (object := HeapObject.initialBoxedScalar byteOrder (.floatBits v)) fun _ => rfl
      refine ⟨_, fun a => kept a ∨ a = left.next, fun _ h => Or.inl h, ?_, hst',
        Value.supportIn_heap (Or.inr rfl)⟩
      rw [← hres]
      exact .float
  | float32 =>
      rename_i v
      obtain ⟨hst', hres⟩ := hst.allocate_fixed
        (object := HeapObject.initialBoxedScalar byteOrder (.float32Bits v)) fun _ => rfl
      refine ⟨_, fun a => kept a ∨ a = left.next, fun _ h => Or.inl h, ?_, hst',
        Value.supportIn_heap (Or.inr rfl)⟩
      rw [← hres]
      exact .float32

/-- The concrete unboxing relation renames: it reads one kept object and keeps the state. -/
theorem UnboxEvaluation.renames {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right left' : State} {byteOrder : ByteOrder} {type : Lean.Expr}
    {value result : Value} (hst : State.RenamedOn rename kept live left right)
    (hvalue : value.SupportIn kept)
    (hunbox : UnboxEvaluation byteOrder type value left left' result) :
    ∃ right' kept', (∀ a, kept a → kept' a) ∧
      UnboxEvaluation byteOrder type (value.rename rename) right right' (result.rename rename) ∧
      State.RenamedOn rename kept' live left' right' ∧ result.SupportIn kept' := by
  cases hunbox with
  | uint8 | uint16 | uint32 =>
      exact ⟨right, kept, fun _ h => h, by constructor, hst, fun _ _ _ => rfl⟩
  | uint64 hlookup htag hpayload hbytes =>
      refine ⟨right, kept, fun _ h => h, .uint64 (hst.lookup hvalue.kept_of_heap hlookup) htag
        (by simp [HeapObject.rename, hpayload, Payload.rename]) hbytes, hst, fun _ _ _ => rfl⟩
  | usize hlookup htag hpayload =>
      refine ⟨right, kept, fun _ h => h, .usize (hst.lookup hvalue.kept_of_heap hlookup) htag
        (by simp [HeapObject.rename, hpayload, Payload.rename]), hst, fun _ _ _ => rfl⟩
  | float hlookup htag hpayload hbytes =>
      refine ⟨right, kept, fun _ h => h, .float (hst.lookup hvalue.kept_of_heap hlookup) htag
        (by simp [HeapObject.rename, hpayload, Payload.rename]) hbytes, hst, fun _ _ _ => rfl⟩
  | float32 hlookup htag hpayload hbytes =>
      refine ⟨right, kept, fun _ h => h, .float32 (hst.lookup hvalue.kept_of_heap hlookup) htag
        (by simp [HeapObject.rename, hpayload, Payload.rename]) hbytes, hst, fun _ _ _ => rfl⟩

/-- Replacing a kept object by one with kept addresses, and the renamed object at the renamed
address. -/
theorem State.RenamedOn.replaceObject {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right : State} (h : State.RenamedOn rename kept live left right)
    {a : Address} (ha : kept a) {object : HeapObject} (hobject : object.SupportIn kept) :
    State.RenamedOn rename kept live (left.replaceObject a object)
      (right.replaceObject (rename a) (object.rename rename)) where
  read_eq := h.read_eq
  read_support := h.read_support
  heap_eq b hb := by
    simp only [State.replaceObject, Heap.insert]
    by_cases hba : b = a
    · subst hba
      simp
    · have hne : rename b ≠ rename a := fun he => hba (h.injective b a hb ha he)
      simp only [hne, hba, ↓reduceIte]
      exact h.heap_eq b hb
  heap_support b o hb hlookup := by
    simp only [State.replaceObject, Heap.insert] at hlookup
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, Option.some.injEq] at hlookup
      subst hlookup
      exact hobject
    · simp only [hba, ↓reduceIte] at hlookup
      exact h.heap_support b o hb hlookup
  injective := h.injective
  kept_below := h.kept_below
  image_below := h.image_below
  next_eq := h.next_eq

/-- Renaming commutes with a change of the counts. -/
theorem HeapObject.withReferences_rename (rename : Address → Address) (object : HeapObject)
    (references : RefCount) :
    (object.withReferences references).rename rename =
      (object.rename rename).withReferences references := rfl

/-- A change of the counts keeps the addresses of an object. -/
theorem HeapObject.SupportIn.withReferences {kept : Address → Prop} {object : HeapObject}
    (h : object.SupportIn kept) (references : RefCount) :
    (object.withReferences references).SupportIn kept := fun r₁ r₂ hr => by
  rw [HeapObject.withReferences_rename, HeapObject.withReferences_rename, h r₁ r₂ hr]

/-- An increment renames: it changes the counts of one kept object. -/
theorem Increment.renames {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right left' : State} {value : Value} {count : Nat}
    {check persistent : Bool} (hst : State.RenamedOn rename kept live left right)
    (hvalue : value.SupportIn kept) (hstep : Increment value count check persistent left left') :
    ∃ right', Increment (value.rename rename) count check persistent right right' ∧
      State.RenamedOn rename kept live left' right' := by
  cases hstep with
  | persistent => exact ⟨right, .persistent _ _ _ _, hst⟩
  | taggedChecked => exact ⟨right, .taggedChecked _ _ _, hst⟩
  | heap hlookup =>
      have ha := hvalue.kept_of_heap
      exact ⟨_, .heap (hst.lookup ha hlookup),
        hst.replaceObject ha ((hst.heap_support _ _ ha hlookup).withReferences _)⟩

/-- A non-final decrement renames: it changes the counts of one kept object. -/
theorem DecrementNonfinal.renames {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right left' : State} {value : Value} {check persistent : Bool}
    {knownObjects : Option Nat} (hst : State.RenamedOn rename kept live left right)
    (hvalue : value.SupportIn kept)
    (hstep : DecrementNonfinal value check persistent knownObjects left left') :
    ∃ right', DecrementNonfinal (value.rename rename) check persistent knownObjects right right' ∧
      State.RenamedOn rename kept live left' right' := by
  cases hstep with
  | persistent => exact ⟨right, .persistent _ _ _ _, hst⟩
  | taggedChecked => exact ⟨right, .taggedChecked _ _ _, hst⟩
  | heap hlookup hdecrement =>
      have ha := hvalue.kept_of_heap
      exact ⟨_, .heap (hst.lookup ha hlookup) hdecrement,
        hst.replaceObject ha ((hst.heap_support _ _ ha hlookup).withReferences _)⟩

/-- The renaming law of a state relation with one value argument and a result value. -/
def Renames₁ (step : Value → State → State → Value → Prop) : Prop :=
  ∀ ⦃rename : Address → Address⦄ ⦃kept : Address → Prop⦄ ⦃live : FVarId → Prop⦄
    ⦃left right left' : State⦄ ⦃value result : Value⦄,
    State.RenamedOn rename kept live left right → value.SupportIn kept →
    step value left left' result →
      ∃ right' kept', (∀ a, kept a → kept' a) ∧
        step (value.rename rename) right right' (result.rename rename) ∧
        State.RenamedOn rename kept' live left' right' ∧ result.SupportIn kept'

/-- Renaming laws of the let primitives, the analogue of `Primitives.LetObservation` for
renamed states. The closure of `applyClosure` and the object of `reuse` come first in the list
of arguments. -/
structure Primitives.LetRenaming (primitives : Primitives) : Prop where
  literal : ∀ literal, Renames (fun _ => primitives.literal literal)
  call : ∀ name, Renames (primitives.call name)
  partialApply : ∀ name, Renames (primitives.partialApply name)
  applyClosure : Renames fun arguments => match arguments with
    | closure :: values => primitives.applyClosure closure values
    | [] => fun _ _ _ => False
  reset : ∀ fields, Renames₁ (primitives.reset fields)
  reuse : ∀ info update, Renames fun arguments => match arguments with
    | object :: values => primitives.reuse object info update values
    | [] => fun _ _ _ => False
  box : ∀ type, Renames₁ (primitives.box type)
  unbox : ∀ type, Renames₁ (primitives.unbox type)

/-- The concrete reference effects keep the let primitives and their renaming laws. -/
theorem Primitives.LetRenaming.withConcreteReferenceEffects {primitives : Primitives}
    (hlets : primitives.LetRenaming) : primitives.withConcreteReferenceEffects.LetRenaming :=
  ⟨hlets.literal, hlets.call, hlets.partialApply, hlets.applyClosure, hlets.reset,
    hlets.reuse, hlets.box, hlets.unbox⟩

/-- The concrete partial application renames: the closure of the renamed fixed arguments is the
renamed closure, allocated at the renamed frontier. -/
theorem closurePartialApply.renames (globals : GlobalInfo) (function : Lean.Name) :
    Renames (closurePartialApply globals function) := by
  intro rename kept live left right left' fixedArgs result hst hargs happly
  obtain ⟨n, harity, hlength, hobjects, rfl, rfl⟩ := closurePartialApply_iff.mp happly
  have hsupport : (HeapObject.initialClosure function n fixedArgs).SupportIn kept := by
    intro r₁ r₂ hr
    show HeapObject.initialClosure function n (fixedArgs.map (Value.rename r₁)) =
      HeapObject.initialClosure function n (fixedArgs.map (Value.rename r₂))
    rw [List.map_congr_left fun v hv => hargs v hv r₁ r₂ hr]
  have hnext : rename left.next = right.next := by simpa using hst.next_eq 0
  refine ⟨(right.allocateClosure function n (fixedArgs.map (Value.rename rename))).1,
    fun a => kept a ∨ a = left.next, fun a h => Or.inl h,
    closurePartialApply_iff.mpr ⟨n, harity, by rw [List.length_map]; exact hlength, ?_, rfl, ?_⟩,
    (hst.allocate hsupport).1, Value.supportIn_heap (Or.inr rfl)⟩
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have hw' := hobjects w hw
    cases w <;> exact hw'
  · show Value.heap (rename left.next) = .heap right.next
    rw [hnext]

/-- The concrete partial applications keep the renaming laws of the let primitives. -/
theorem Primitives.LetRenaming.withPartialApply {primitives : Primitives}
    (hlets : primitives.LetRenaming) (globals : GlobalInfo) :
    (primitives.withPartialApply globals).LetRenaming :=
  ⟨hlets.literal, hlets.call, closurePartialApply.renames globals, hlets.applyClosure,
    hlets.reset, hlets.reuse, hlets.box, hlets.unbox⟩

end CertiLean.Runtime

namespace CertiLean.Source.Model

open CertiLean.Runtime

/-- A natural number representation with kept addresses is renamed with the state. -/
theorem NatRep.rename {ρ : Address → Address} {kept : Address → Prop} {live : Lean.FVarId → Prop}
    {s t : State} {n : Nat} {v : Value} (hst : State.RenamedOn ρ kept live s t)
    (hv : v.SupportIn kept) (h : NatRep s n v) : NatRep t n (v.rename ρ) := by
  rcases h with ⟨hlt, rfl⟩ | ⟨hle, a, o, rfl, ho, hp⟩
  · exact .inl ⟨hlt, rfl⟩
  · refine .inr ⟨hle, ρ a, o.rename ρ, rfl, hst.lookup hv.kept_of_heap ho, ?_⟩
    simp [HeapObject.rename, hp, Payload.rename]

/-- An integer representation with kept addresses is renamed with the state. -/
theorem IntRep.rename {ρ : Address → Address} {kept : Address → Prop} {live : Lean.FVarId → Prop}
    {s t : State} {i : Int} {v : Value} (hst : State.RenamedOn ρ kept live s t)
    (hv : v.SupportIn kept) (h : IntRep s i v) : IntRep t i (v.rename ρ) := by
  rcases h with ⟨hsmall, rfl⟩ | ⟨hsmall, a, o, rfl, ho, hp⟩
  · exact .inl ⟨hsmall, rfl⟩
  · refine .inr ⟨hsmall, ρ a, o.rename ρ, rfl, hst.lookup hv.kept_of_heap ho, ?_⟩
    simp [HeapObject.rename, hp, Payload.rename]

/-- Integer representations with kept addresses are renamed with the state. -/
theorem IntReps.rename {ρ : Address → Address} {kept : Address → Prop} {live : Lean.FVarId → Prop}
    {s t : State} {is : List Int} {vs : List Value} (hst : State.RenamedOn ρ kept live s t)
    (hvs : ∀ v ∈ vs, v.SupportIn kept) (h : IntReps s is vs) :
    IntReps t is (vs.map (Value.rename ρ)) := by
  induction h with
  | nil => exact .nil
  | cons head _ ih =>
      exact .cons (IntRep.rename hst (hvs _ List.mem_cons_self) head)
        (ih fun v hv => hvs v (List.mem_cons_of_mem _ hv))

/-- A renamed value at an address is a heap value at an address that renames to it. -/
theorem _root_.CertiLean.Runtime.Value.rename_eq_heap {ρ : Address → Address} {v : Value}
    {b : Address} (h : v.rename ρ = .heap b) : ∃ a, v = .heap a ∧ ρ a = b := by
  cases v with
  | heap a => exact ⟨a, rfl, Value.heap.inj h⟩
  | _ => cases h

/-- A renamed tagged value is the same tagged value. -/
theorem _root_.CertiLean.Runtime.Value.rename_eq_tagged {ρ : Address → Address} {v : Value}
    {n : Nat} (h : v.rename ρ = .tagged n) : v = .tagged n := by
  cases v with
  | heap a => cases h
  | _ => exact h

/-- The retained argument of an `Int` step is renamed with the arguments. -/
theorem IntOp.retained?_rename (ρ : Address → Address) (op : IntOp) (vs : List Value) :
    op.retained? (vs.map (Value.rename ρ)) = (op.retained? vs).map ρ := by
  cases h : op.retained? vs with
  | some a =>
      obtain ⟨hop, rfl⟩ := IntOp.retained?_some h
      rcases hop with rfl | rfl <;> rfl
  | none =>
      cases h' : op.retained? (vs.map (Value.rename ρ)) with
      | none => rfl
      | some b =>
          obtain ⟨hop, hvs⟩ := IntOp.retained?_some h'
          rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, vs⟩⟩⟩ <;> simp at hvs
          obtain ⟨h₁, h₂⟩ := hvs
          obtain ⟨a, rfl, -⟩ := Value.rename_eq_heap h₁
          obtain rfl := Value.rename_eq_tagged h₂
          rcases hop with rfl | rfl <;> exact (Option.some_ne_none _ h).elim

/-- The retained argument of `Nat.mod` is renamed with the arguments. -/
theorem natModRetained?_rename (ρ : Address → Address) (va vb : Value) :
    natModRetained? (va.rename ρ) (vb.rename ρ) = (natModRetained? va vb).map ρ := by
  cases va <;> cases vb <;> first | rfl | (rename_i n; cases n <;> rfl)

/-- The retained argument of `Nat.mod` is the dividend. -/
theorem natModRetained?_heap {va vb : Value} {a : Address} (h : natModRetained? va vb = some a) :
    va = .heap a := by
  cases va <;> cases vb <;> first | (cases h) | (rename_i n; cases n <;> cases h <;> rfl)

/-- The words of renamed arguments are the words of the arguments. -/
theorem words?_rename (ρ : Address → Address) :
    ∀ (kinds : List RowKind) (arguments : List Value),
      RowKind.words? kinds (arguments.map (Value.rename ρ)) = RowKind.words? kinds arguments
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | kind :: kinds, .scalar s :: arguments => by
      show ((kind.word? s).bind fun w =>
          (RowKind.words? kinds (arguments.map (Value.rename ρ))).map fun ws => (w, ws)) =
        (kind.word? s).bind fun w => (RowKind.words? kinds arguments).map fun ws => (w, ws)
      rw [words?_rename ρ kinds arguments]
  | _ :: _, .heap _ :: _ => rfl
  | _ :: _, .tagged _ :: _ => rfl

/-- A row call reads only the words of its arguments. -/
theorem rowCall?_rename (ρ : Address → Address) (name : Lean.Name) (arguments : List Value) :
    rowCall? name (arguments.map (Value.rename ρ)) = rowCall? name arguments := by
  simp only [rowCall?, Source.Row.call, words?_rename]

/-- The renaming law of a built `Int` result. -/
theorem IntResult.renames {ρ : Address → Address} {kept : Address → Prop}
    {live : Lean.FVarId → Prop} {s t s' : State} {i : Int} {r : Value}
    (hst : State.RenamedOn ρ kept live s t) (h : IntResult s i s' r) :
    ∃ t' kept', (∀ a, kept a → kept' a) ∧ IntResult t i t' (r.rename ρ) ∧
      State.RenamedOn ρ kept' live s' t' ∧ r.SupportIn kept' := by
  rcases h with ⟨small, rfl, rfl⟩ | ⟨big, rfl, rfl⟩
  · exact ⟨t, kept, fun _ h => h, Or.inl ⟨small, rfl, rfl⟩, hst, fun _ _ _ => rfl⟩
  · obtain ⟨hst', hres⟩ := hst.allocate_fixed (object := intObject i) fun _ => rfl
    exact ⟨_, fun a => kept a ∨ a = s.next, fun _ h => Or.inl h, Or.inr ⟨big, rfl, hres.symm⟩,
      hst', Value.supportIn_heap (Or.inr rfl)⟩

/-- The renaming law of the result of `Int.ofNat`. -/
theorem IntOfNatResult.renames {ρ : Address → Address} {kept : Address → Prop}
    {live : Lean.FVarId → Prop} {s t s' : State} {n : Nat} {v r : Value}
    (hst : State.RenamedOn ρ kept live s t) (hv : v.SupportIn kept)
    (h : IntOfNatResult s n v s' r) :
    ∃ t' kept', (∀ a, kept a → kept' a) ∧ IntOfNatResult t n (v.rename ρ) t' (r.rename ρ) ∧
      State.RenamedOn ρ kept' live s' t' ∧ r.SupportIn kept' := by
  rcases h with ⟨range, rfl, rfl⟩ | ⟨low, high, rfl, rfl⟩
  · exact ⟨t, kept, fun _ h => h, Or.inl ⟨range, rfl, rfl⟩, hst, hv⟩
  · obtain ⟨hst', hres⟩ := hst.allocate_fixed (object := HeapObject.initialMPZ n) fun _ => rfl
    exact ⟨_, fun a => kept a ∨ a = s.next, fun _ h => Or.inl h,
      Or.inr ⟨low, high, rfl, hres.symm⟩, hst', Value.supportIn_heap (Or.inr rfl)⟩

/-- The renaming law of the result of an `Int` step. -/
theorem IntOp.Result.renames {ρ : Address → Address} {kept : Address → Prop}
    {live : Lean.FVarId → Prop} {op : IntOp} {vs : List Value} {s t s' : State} {i : Int}
    {r : Value} (hst : State.RenamedOn ρ kept live s t) (hvs : ∀ v ∈ vs, v.SupportIn kept)
    (h : op.Result vs s i s' r) :
    ∃ t' kept', (∀ a, kept a → kept' a) ∧ op.Result (vs.map (Value.rename ρ)) t i t' (r.rename ρ) ∧
      State.RenamedOn ρ kept' live s' t' ∧ r.SupportIn kept' := by
  unfold IntOp.Result at h ⊢
  rw [IntOp.retained?_rename]
  cases hret : op.retained? vs with
  | some a =>
      rw [hret] at h
      simp only [Option.map]
      obtain ⟨rfl, step⟩ := h
      have hsupp : (Value.heap a).SupportIn kept := by
        obtain ⟨-, rfl⟩ := IntOp.retained?_some hret
        exact hvs _ (by simp)
      obtain ⟨t', step', hst'⟩ := Increment.renames hst hsupp step
      exact ⟨t', kept, fun _ h => h, ⟨rfl, step'⟩, hst', hsupp⟩
  | none =>
      rw [hret] at h
      simp only [Option.map]
      exact IntResult.renames hst h

/-- The renaming law of the result of `Nat.mod`. -/
theorem NatModResult.renames {ρ : Address → Address} {kept : Address → Prop}
    {live : Lean.FVarId → Prop} {va vb : Value} {s t s' : State} {n : Nat} {r : Value}
    (hst : State.RenamedOn ρ kept live s t) (hva : va.SupportIn kept)
    (h : NatModResult va vb s n s' r) :
    ∃ t' kept', (∀ a, kept a → kept' a) ∧
      NatModResult (va.rename ρ) (vb.rename ρ) t n t' (r.rename ρ) ∧
      State.RenamedOn ρ kept' live s' t' ∧ r.SupportIn kept' := by
  unfold NatModResult at h ⊢
  rw [natModRetained?_rename]
  cases hret : natModRetained? va vb with
  | some a =>
      rw [hret] at h
      simp only [Option.map]
      obtain ⟨rfl, step⟩ := h
      have hsupp : (Value.heap a).SupportIn kept := by
        rw [← natModRetained?_heap hret]
        exact hva
      obtain ⟨t', step', hst'⟩ := Increment.renames hst hsupp step
      exact ⟨t', kept, fun _ h => h, ⟨rfl, step'⟩, hst', hsupp⟩
  | none =>
      rw [hret] at h
      simp only [Option.map]
      exact LiteralEvaluation.renames _ _ hst (values := []) (fun _ h => nomatch h) h

/-- The renaming law of the reference of `lean_nat_abs`. -/
theorem NatAbsKept.renames {ρ : Address → Address} {kept : Address → Prop}
    {live : Lean.FVarId → Prop} {i : Int} {va : Value} {s t k : State}
    (hst : State.RenamedOn ρ kept live s t) (hva : va.SupportIn kept) (h : NatAbsKept i va s k) :
    ∃ kt, NatAbsKept i (va.rename ρ) t kt ∧ State.RenamedOn ρ kept live k kt := by
  cases va with
  | heap a =>
      change (if 0 ≤ i then ∃ s₁, Increment (.heap a) 1 true false s s₁ ∧
        DecrementNonfinal (.heap a) true false none s₁ k else k = s) at h
      show ∃ kt, (if 0 ≤ i then ∃ s₁, Increment (.heap (ρ a)) 1 true false t s₁ ∧
        DecrementNonfinal (.heap (ρ a)) true false none s₁ kt else kt = t) ∧
        State.RenamedOn ρ kept live k kt
      split at h
      · rename_i hi
        obtain ⟨s₁, increment, drop⟩ := h
        obtain ⟨t₁, increment', hst₁⟩ := Increment.renames hst hva increment
        obtain ⟨t₂, drop', hst₂⟩ := DecrementNonfinal.renames hst₁ hva drop
        exact ⟨t₂, by simp only [hi, ↓reduceIte]; exact ⟨t₁, increment', drop'⟩, hst₂⟩
      · rename_i hi
        subst h
        exact ⟨t, by simp only [hi, ↓reduceIte], hst⟩
  | tagged _ | scalar _ =>
      change k = s at h
      subst h
      exact ⟨t, rfl, hst⟩

/-- **The modeled externs rename.** Every step of `Prim` reads its arguments through `NatRep`,
`IntRep` and the words of scalars, and changes only kept objects and the allocation frontier. -/
theorem Prim.renames (name : Lean.Name) : Renames (Prim name) := by
  intro ρ kept live left right left' values result hst hvalues h
  induction h generalizing right with
  | natAdd ha hb hr =>
      obtain ⟨right', kept', hk, hr', hst', hsupp⟩ := LiteralEvaluation.renames _ _ hst hvalues hr
      exact ⟨right', kept', hk, .natAdd (NatRep.rename hst (hvalues _ (by simp)) ha)
        (NatRep.rename hst (hvalues _ (by simp)) hb) hr', hst', hsupp⟩
  | natSub ha hb hr =>
      obtain ⟨right', kept', hk, hr', hst', hsupp⟩ := LiteralEvaluation.renames _ _ hst hvalues hr
      exact ⟨right', kept', hk, .natSub (NatRep.rename hst (hvalues _ (by simp)) ha)
        (NatRep.rename hst (hvalues _ (by simp)) hb) hr', hst', hsupp⟩
  | natMul ha hb hr =>
      obtain ⟨right', kept', hk, hr', hst', hsupp⟩ := LiteralEvaluation.renames _ _ hst hvalues hr
      exact ⟨right', kept', hk, .natMul (NatRep.rename hst (hvalues _ (by simp)) ha)
        (NatRep.rename hst (hvalues _ (by simp)) hb) hr', hst', hsupp⟩
  | natDecEq ha hb =>
      exact ⟨right, kept, fun _ h => h, .natDecEq (NatRep.rename hst (hvalues _ (by simp)) ha)
        (NatRep.rename hst (hvalues _ (by simp)) hb), hst, fun _ _ _ => rfl⟩
  | natDecLt ha hb =>
      exact ⟨right, kept, fun _ h => h, .natDecLt (NatRep.rename hst (hvalues _ (by simp)) ha)
        (NatRep.rename hst (hvalues _ (by simp)) hb), hst, fun _ _ _ => rfl⟩
  | natDecLe ha hb =>
      exact ⟨right, kept, fun _ h => h, .natDecLe (NatRep.rename hst (hvalues _ (by simp)) ha)
        (NatRep.rename hst (hvalues _ (by simp)) hb), hst, fun _ _ _ => rfl⟩
  | intDecEq ha hb =>
      exact ⟨right, kept, fun _ h => h, .intDecEq (IntRep.rename hst (hvalues _ (by simp)) ha)
        (IntRep.rename hst (hvalues _ (by simp)) hb), hst, fun _ _ _ => rfl⟩
  | intDecLt ha hb =>
      exact ⟨right, kept, fun _ h => h, .intDecLt (IntRep.rename hst (hvalues _ (by simp)) ha)
        (IntRep.rename hst (hvalues _ (by simp)) hb), hst, fun _ _ _ => rfl⟩
  | intDecLe ha hb =>
      exact ⟨right, kept, fun _ h => h, .intDecLe (IntRep.rename hst (hvalues _ (by simp)) ha)
        (IntRep.rename hst (hvalues _ (by simp)) hb), hst, fun _ _ _ => rfl⟩
  | intOfNat ha hr =>
      have hva := hvalues _ List.mem_cons_self
      obtain ⟨right', kept', hk, hr', hst', hsupp⟩ := IntOfNatResult.renames hst hva hr
      exact ⟨right', kept', hk, .intOfNat (NatRep.rename hst hva ha) hr', hst', hsupp⟩
  | intArith reps eval hr =>
      obtain ⟨right', kept', hk, hr', hst', hsupp⟩ := IntOp.Result.renames hst hvalues hr
      exact ⟨right', kept', hk, .intArith (IntReps.rename hst hvalues reps) eval hr', hst', hsupp⟩
  | usizeToNat small => exact ⟨right, kept, fun _ h => h, .usizeToNat small, hst, fun _ _ _ => rfl⟩
  | uint64ToNat small =>
      exact ⟨right, kept, fun _ h => h, .uint64ToNat small, hst, fun _ _ _ => rfl⟩
  | @objTagNat left erased value tag read =>
      refine ⟨right, kept, fun _ h => h, .objTagNat ?_, hst, fun _ _ _ => rfl⟩
      cases value with
      | scalar _ | tagged _ => exact read
      | heap address =>
        have held := (hvalues (.heap address) (by simp)).kept_of_heap
        change objectTag? right (.heap (ρ address)) = some tag
        simp only [objectTag?, hst.heap_eq address held] at read ⊢
        cases lookup : left.heap address with
        | none => simp [lookup] at read
        | some object =>
          cases payload : object.payload <;>
            simp [lookup, HeapObject.rename, Payload.rename, payload] at read ⊢
          exact read
  | uintToNat named word =>
      exact ⟨right, kept, fun _ h => h, .uintToNat named word, hst, fun _ _ _ => rfl⟩
  | uintOfNat named small =>
      exact ⟨right, kept, fun _ h => h, .uintOfNat named small, hst, fun _ _ _ => rfl⟩
  | intOfInt named small =>
      exact ⟨right, kept, fun _ h => h, .intOfInt named small, hst, fun _ _ _ => rfl⟩
  | uintOfBitVec named small =>
      exact ⟨right, kept, fun _ h => h, .uintOfBitVec named small, hst, fun _ _ _ => rfl⟩
  | row hrow =>
      obtain ⟨row, words, w, -, -, -, rfl⟩ := rowCall?_eq_some hrow
      exact ⟨right, kept, fun _ h => h, .row (by rw [rowCall?_rename]; exact hrow), hst,
        fun _ _ _ => rfl⟩
  | cAlias named ne _ ih =>
      obtain ⟨right', kept', hk, h', hst', hsupp⟩ := ih hst hvalues
      exact ⟨right', kept', hk, .cAlias named ne h', hst', hsupp⟩
  | natDiv ha hb hr =>
      obtain ⟨right', kept', hk, hr', hst', hsupp⟩ := LiteralEvaluation.renames _ _ hst hvalues hr
      exact ⟨right', kept', hk, .natDiv (NatRep.rename hst (hvalues _ (by simp)) ha)
        (NatRep.rename hst (hvalues _ (by simp)) hb) hr', hst', hsupp⟩
  | natLand ha hb hr =>
      obtain ⟨right', kept', hk, hr', hst', hsupp⟩ := LiteralEvaluation.renames _ _ hst hvalues hr
      exact ⟨right', kept', hk, .natLand (NatRep.rename hst (hvalues _ (by simp)) ha)
        (NatRep.rename hst (hvalues _ (by simp)) hb) hr', hst', hsupp⟩
  | natLor ha hb hr =>
      obtain ⟨right', kept', hk, hr', hst', hsupp⟩ := LiteralEvaluation.renames _ _ hst hvalues hr
      exact ⟨right', kept', hk, .natLor (NatRep.rename hst (hvalues _ (by simp)) ha)
        (NatRep.rename hst (hvalues _ (by simp)) hb) hr', hst', hsupp⟩
  | natXor ha hb hr =>
      obtain ⟨right', kept', hk, hr', hst', hsupp⟩ := LiteralEvaluation.renames _ _ hst hvalues hr
      exact ⟨right', kept', hk, .natXor (NatRep.rename hst (hvalues _ (by simp)) ha)
        (NatRep.rename hst (hvalues _ (by simp)) hb) hr', hst', hsupp⟩
  | natShiftRight ha hb guard hr =>
      obtain ⟨right', kept', hk, hr', hst', hsupp⟩ := LiteralEvaluation.renames _ _ hst hvalues hr
      exact ⟨right', kept', hk, .natShiftRight (NatRep.rename hst (hvalues _ (by simp)) ha)
        (NatRep.rename hst (hvalues _ (by simp)) hb) guard hr', hst', hsupp⟩
  | natMod ha hb hr =>
      have hva := hvalues _ List.mem_cons_self
      obtain ⟨right', kept', hk, hr', hst', hsupp⟩ := NatModResult.renames hst hva hr
      exact ⟨right', kept', hk, .natMod (NatRep.rename hst hva ha)
        (NatRep.rename hst (hvalues _ (by simp)) hb) hr', hst', hsupp⟩
  | intNatAbs ha hk hr =>
      have hva := hvalues _ List.mem_cons_self
      obtain ⟨kt, hk', hstk⟩ := NatAbsKept.renames hst hva hk
      obtain ⟨right', kept', hkk, hr', hst', hsupp⟩ :=
        LiteralEvaluation.renames _ _ hstk hvalues hr
      exact ⟨right', kept', hkk, .intNatAbs (IntRep.rename hst hva ha) hk' hr', hst', hsupp⟩

/-- **The let primitives of `prims` rename**, for every program: the literal, boxing and
unboxing relations are the concrete ones, the calls are the modeled externs (`Prim.renames`),
and the partial and closure applications, `reset` and `reuse` are empty. -/
theorem prims_letRenaming : prims.LetRenaming where
  literal := LiteralEvaluation.renames _
  call := Prim.renames
  partialApply _ _ _ _ _ _ _ _ _ _ _ h := False.elim h
  applyClosure := by
    intro _ _ _ _ _ _ arguments _ _ _ h
    cases arguments <;> exact h.elim
  reset _ _ _ _ _ _ _ _ _ _ _ h := False.elim h
  reuse := by
    intro _ _ _ _ _ _ _ _ arguments _ _ _ h
    cases arguments <;> exact h.elim
  box _ _ _ _ _ _ _ _ _ hst _ h := BoxEvaluation.renames hst h
  unbox _ _ _ _ _ _ _ _ _ hst hv h := UnboxEvaluation.renames hst hv h

end CertiLean.Source.Model

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- The erased value has no address. -/
theorem Value.SupportIn.erased (kept : Address → Prop) : Value.erased.SupportIn kept :=
  fun _ _ _ => rfl

/-- An argument that reads only live locals evaluates in renamed states of the logical model to
the renamed value, which has kept addresses. -/
theorem State.RenamedOn.evalArg {primitives : Primitives} {rename : Address → Address}
    {kept : Address → Prop} {live : FVarId → Prop} {left right : State} {arg : Arg .impure}
    {value : (Source.Ownership.logicalModel primitives).Value}
    (hst : State.RenamedOn rename kept live left right) (hreads : ArgReadsIn live arg)
    (heval : EvalArg (Source.Ownership.logicalModel primitives) left arg value) :
    EvalArg (Source.Ownership.logicalModel primitives) right arg (Value.rename rename value) ∧
      Value.SupportIn kept value := by
  cases heval with
  | erased => exact ⟨.erased, Value.SupportIn.erased kept⟩
  | fvar hread =>
      have hleft : left.read _ = some value := hread
      refine ⟨.fvar ?_, hst.read_support _ _ hreads hleft⟩
      show right.read _ = some (Value.rename rename value)
      rw [hst.read_eq _ hreads, hleft]
      rfl

/-- Arguments that read only live locals evaluate in renamed states of the logical model to the
renamed values, which have kept addresses. -/
theorem State.RenamedOn.evalArgs {primitives : Primitives} {rename : Address → Address}
    {kept : Address → Prop} {live : FVarId → Prop} {left right : State}
    {args : List (Arg .impure)} {values : List (Source.Ownership.logicalModel primitives).Value}
    (hst : State.RenamedOn rename kept live left right)
    (hreads : ∀ arg ∈ args, ArgReadsIn live arg)
    (heval : EvalArgs (Source.Ownership.logicalModel primitives) left args values) :
    EvalArgs (Source.Ownership.logicalModel primitives) right args
        (values.map (Value.rename rename)) ∧ ∀ value ∈ values, Value.SupportIn kept value := by
  induction heval with
  | nil => exact ⟨.nil, fun _ h => nomatch h⟩
  | cons harg _ ih =>
      obtain ⟨h₁, s₁⟩ := hst.evalArg (hreads _ List.mem_cons_self) harg
      obtain ⟨h₂, s₂⟩ := ih fun arg hmem => hreads arg (List.mem_cons_of_mem _ hmem)
      refine ⟨.cons h₁ h₂, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact s₁
      · exact s₂ v hv

/-- The case tag of a value with kept addresses is the case tag of its renaming in the renamed
state: a renamed object keeps its header. -/
theorem State.RenamedOn.caseTag?_rename {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right : State} (hst : State.RenamedOn rename kept live left right)
    {value : Value} (hvalue : value.SupportIn kept) :
    (value.rename rename).caseTag? right = value.caseTag? left := by
  cases value with
  | heap a =>
      show (right.heap (rename a)).map (·.header.tag) = (left.heap a).map (·.header.tag)
      rw [hst.heap_eq a hvalue.kept_of_heap]
      cases left.heap a <;> rfl
  | tagged _ => rfl
  | scalar _ => rfl

/-- An object projection from a kept object reads the renamed field in the renamed state, which
has kept addresses; it keeps the state. -/
theorem State.RenamedOn.objectProjection {rename : Address → Address} {kept : Address → Prop}
    {live : Lean.FVarId → Prop} {left right left' : State}
    (hst : State.RenamedOn rename kept live left right) {index : Nat} {value result : Value}
    (hvalue : value.SupportIn kept) (hproj : ObjectProjection index value left left' result) :
    left' = left ∧
      ObjectProjection index (value.rename rename) right right (result.rename rename) ∧
      result.SupportIn kept := by
  cases hproj with
  | constructor hlookup hpayload hfield =>
      have ha := hvalue.kept_of_heap
      have hpayload' := congrArg (Payload.rename rename) hpayload
      refine ⟨rfl, .constructor (hst.lookup ha hlookup) hpayload' ?_,
        (hst.heap_support _ _ ha hlookup).field hpayload hfield⟩
      rw [List.getElem?_map, hfield]
      rfl

/-- A machine-word projection from a kept object reads the same scalar in the renamed state. -/
theorem State.RenamedOn.usizeProjection {rename : Address → Address} {kept : Address → Prop}
    {live : Lean.FVarId → Prop} {left right left' : State}
    (hst : State.RenamedOn rename kept live left right) {index : Nat} {value result : Value}
    (hvalue : value.SupportIn kept) (hproj : USizeProjection index value left left' result) :
    left' = left ∧
      USizeProjection index (value.rename rename) right right (result.rename rename) ∧
      result.SupportIn kept := by
  cases hproj with
  | constructor hlookup hpayload hindex hfield =>
      have ha := hvalue.kept_of_heap
      have hpayload' := congrArg (Payload.rename rename) hpayload
      refine ⟨rfl, .constructor (hst.lookup ha hlookup) hpayload' ?_ ?_, fun _ _ _ => rfl⟩
      · rw [List.length_map]
        exact hindex
      · rw [List.length_map]
        exact hfield

/-- A scalar projection from a kept object reads the same scalar in the renamed state. -/
theorem State.RenamedOn.scalarProjection {rename : Address → Address} {kept : Address → Prop}
    {live : Lean.FVarId → Prop} {left right left' : State}
    (hst : State.RenamedOn rename kept live left right) {byteOrder : ByteOrder}
    {wordIndex offset : Nat} {type : Lean.Expr} {value result : Value}
    (hvalue : value.SupportIn kept)
    (hproj : ScalarProjection byteOrder wordIndex offset type value left left' result) :
    left' = left ∧
      ScalarProjection byteOrder wordIndex offset type (value.rename rename) right right
        (result.rename rename) ∧
      result.SupportIn kept := by
  cases hproj with
  | constructor hlookup hpayload hindex htype hbytes hbound hslice =>
      have ha := hvalue.kept_of_heap
      have hpayload' := congrArg (Payload.rename rename) hpayload
      refine ⟨rfl, .constructor (hst.lookup ha hlookup) hpayload' ?_ htype hbytes hbound hslice,
        fun _ _ _ => rfl⟩
      rw [List.length_map]
      exact hindex

/-- The logical `isShared` of a kept object answers the same flag in the renamed state. -/
theorem State.RenamedOn.isSharedLogical {rename : Address → Address} {kept : Address → Prop}
    {live : Lean.FVarId → Prop} {left right left' : State}
    (hst : State.RenamedOn rename kept live left right) {value result : Value}
    (hvalue : value.SupportIn kept)
    (hshared : IsSharedLogical value left left' result) :
    left' = left ∧
      IsSharedLogical (value.rename rename) right right (result.rename rename) ∧
      result.SupportIn kept := by
  cases hshared with
  | heap hlookup =>
      exact ⟨rfl, .heap (hst.lookup hvalue.kept_of_heap hlookup), fun _ _ _ => rfl⟩

/-- A live local reads the renamed value in the renamed state, with kept addresses. -/
theorem State.RenamedOn.read_live {rename : Address → Address} {kept : Address → Prop}
    {live : Lean.FVarId → Prop} {left right : State}
    (hst : State.RenamedOn rename kept live left right) {y : Lean.FVarId} {value : Value}
    (hy : live y) (hread : left.read y = some value) :
    right.read y = some (value.rename rename) ∧ value.SupportIn kept :=
  ⟨by rw [hst.read_eq y hy, hread]; rfl, hst.read_support y value hy hread⟩

/-- Kept addresses of a head and a tail. -/
theorem Value.SupportIn.cons {kept : Address → Prop} {value : Value} {values : List Value}
    (h : value.SupportIn kept) (hs : ∀ v ∈ values, v.SupportIn kept) :
    ∀ v ∈ value :: values, v.SupportIn kept := fun v hv => by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact h
  · exact hs v hv

/-- **A let value that reads only live locals evaluates in renamed states of the logical model**
to the renamed value and a renamed state, for more kept addresses, given the renaming laws of the
let primitives. -/
theorem State.RenamedOn.evalLet {primitives : Primitives} (hlets : primitives.LetRenaming)
    {rename : Address → Address} {kept : Address → Prop} {live : Lean.FVarId → Prop}
    {left right left' : (Source.Ownership.logicalModel primitives).State} {type : Lean.Expr}
    {value : Lean.Compiler.LCNF.LetValue .impure}
    {result : (Source.Ownership.logicalModel primitives).Value}
    (hst : State.RenamedOn rename kept live left right) (hreads : LetValueReadsIn live value)
    (heval : EvalLet (Source.Ownership.logicalModel primitives) left type value left' result) :
    ∃ right' kept', (∀ a, kept a → kept' a) ∧
      EvalLet (Source.Ownership.logicalModel primitives) right type value right'
        (Value.rename rename result) ∧
      State.RenamedOn rename kept' live left' right' ∧ Value.SupportIn kept' result := by
  cases heval with
  | literal hliteral =>
      obtain ⟨right', kept', hk, hright, hst', hres⟩ := hlets.literal _ hst
        (fun _ h => nomatch h : ∀ v ∈ ([] : List Value), v.SupportIn kept) hliteral
      exact ⟨right', kept', hk, .literal hright, hst', hres⟩
  | erased => exact ⟨right, kept, fun _ h => h, .erased, hst, Value.SupportIn.erased kept⟩
  | closureApply hfn hargs happly =>
      obtain ⟨hfnReads, hargsReads⟩ := hreads
      obtain ⟨hfn', hfnSupport⟩ := hst.read_live hfnReads hfn
      obtain ⟨hargs', hargsSupport⟩ := hst.evalArgs hargsReads hargs
      obtain ⟨right', kept', hk, hright, hst', hres⟩ :=
        hlets.applyClosure hst (hfnSupport.cons hargsSupport) happly
      exact ⟨right', kept', hk, .closureApply hfn' hargs' hright, hst', hres⟩
  | constructor hargs halloc =>
      obtain ⟨hargs', hsupport⟩ := hst.evalArgs hreads hargs
      obtain ⟨right', kept', hk, hright, hst', hres⟩ :=
        ConstructorAllocation.renames _ hst hsupport halloc
      exact ⟨right', kept', hk, .constructor hargs' hright, hst', hres⟩
  | objectProjection hobject hproj =>
      obtain ⟨hobject', hsupport⟩ := hst.read_live hreads hobject
      obtain ⟨rfl, hproj', hres⟩ := hst.objectProjection hsupport hproj
      exact ⟨right, kept, fun _ h => h, .objectProjection hobject' hproj', hst, hres⟩
  | usizeProjection hobject hproj =>
      obtain ⟨hobject', hsupport⟩ := hst.read_live hreads hobject
      obtain ⟨rfl, hproj', hres⟩ := hst.usizeProjection hsupport hproj
      exact ⟨right, kept, fun _ h => h, .usizeProjection hobject' hproj', hst, hres⟩
  | scalarProjection hobject hproj =>
      obtain ⟨hobject', hsupport⟩ := hst.read_live hreads hobject
      obtain ⟨rfl, hproj', hres⟩ := hst.scalarProjection hsupport hproj
      exact ⟨right, kept, fun _ h => h, .scalarProjection hobject' hproj', hst, hres⟩
  | fullApply hargs hcall =>
      obtain ⟨hargs', hsupport⟩ := hst.evalArgs hreads hargs
      obtain ⟨right', kept', hk, hright, hst', hres⟩ := hlets.call _ hst hsupport hcall
      exact ⟨right', kept', hk, .fullApply hargs' hright, hst', hres⟩
  | partialApply hargs hpartial =>
      obtain ⟨hargs', hsupport⟩ := hst.evalArgs hreads hargs
      obtain ⟨right', kept', hk, hright, hst', hres⟩ :=
        hlets.partialApply _ hst hsupport hpartial
      exact ⟨right', kept', hk, .partialApply hargs' hright, hst', hres⟩
  | reset hobject hreset =>
      obtain ⟨hobject', hsupport⟩ := hst.read_live hreads hobject
      obtain ⟨right', kept', hk, hright, hst', hres⟩ := hlets.reset _ hst hsupport hreset
      exact ⟨right', kept', hk, .reset hobject' hright, hst', hres⟩
  | reuse hobject hargs hreuse =>
      obtain ⟨hobjectReads, hargsReads⟩ := hreads
      obtain ⟨hobject', hobjectSupport⟩ := hst.read_live hobjectReads hobject
      obtain ⟨hargs', hargsSupport⟩ := hst.evalArgs hargsReads hargs
      obtain ⟨right', kept', hk, hright, hst', hres⟩ :=
        hlets.reuse _ _ hst (hobjectSupport.cons hargsSupport) hreuse
      exact ⟨right', kept', hk, .reuse hobject' hargs' hright, hst', hres⟩
  | box hvalue hbox =>
      obtain ⟨hvalue', hsupport⟩ := hst.read_live hreads hvalue
      obtain ⟨right', kept', hk, hright, hst', hres⟩ := hlets.box _ hst hsupport hbox
      exact ⟨right', kept', hk, .box hvalue' hright, hst', hres⟩
  | unbox hvalue hunbox =>
      obtain ⟨hvalue', hsupport⟩ := hst.read_live hreads hvalue
      obtain ⟨right', kept', hk, hright, hst', hres⟩ := hlets.unbox _ hst hsupport hunbox
      exact ⟨right', kept', hk, .unbox hvalue' hright, hst', hres⟩
  | isShared hvalue hshared =>
      obtain ⟨hvalue', hsupport⟩ := hst.read_live hreads hvalue
      obtain ⟨rfl, hshared', hres⟩ := hst.isSharedLogical hsupport hshared
      exact ⟨right, kept, fun _ h => h, .isShared hvalue' hshared', hst, hres⟩

/-- Binding parameters to values with kept addresses in the left state, and to their renamings in
the right one, keeps the relation. -/
theorem State.RenamedOn.bindParams {primitives : Primitives} {rename : Address → Address}
    {kept : Address → Prop} {live : FVarId → Prop} {params : List (Param .impure)} :
    ∀ {values : List (Source.Ownership.logicalModel primitives).Value}
      {left right left' : (Source.Ownership.logicalModel primitives).State},
      State.RenamedOn rename kept live left right → (∀ v ∈ values, Value.SupportIn kept v) →
      bindParams (Source.Ownership.logicalModel primitives) params values left = some left' →
      ∃ right', bindParams (Source.Ownership.logicalModel primitives) params
          (values.map (Value.rename rename)) right = some right' ∧
        State.RenamedOn rename kept live left' right' := by
  induction params with
  | nil =>
      intro values left right left' hst _ hbind
      cases values with
      | nil =>
          obtain rfl : left = left' := Option.some.inj hbind
          exact ⟨right, rfl, hst⟩
      | cons _ _ => exact nomatch (show (none : Option State) = some left' from hbind)
  | cons param params ih =>
      intro values left right left' hst hvalues hbind
      cases values with
      | nil => exact nomatch (show (none : Option State) = some left' from hbind)
      | cons v vs =>
          exact ih (hst.write param.fvarId (hvalues v List.mem_cons_self))
            (fun w hw => hvalues w (List.mem_cons_of_mem _ hw)) hbind

/-- `State.RenamedOn.bindParams`, where the bound parameters become live as well. -/
theorem State.RenamedOn.bindParams_live {primitives : Primitives} {rename : Address → Address}
    {kept : Address → Prop} {params : List (Param .impure)} :
    ∀ {live : FVarId → Prop} {values : List (Source.Ownership.logicalModel primitives).Value}
      {left right left' : (Source.Ownership.logicalModel primitives).State},
      State.RenamedOn rename kept live left right → (∀ v ∈ values, Value.SupportIn kept v) →
      CertiLean.bindParams (Source.Ownership.logicalModel primitives) params values left =
        some left' →
      ∃ right', CertiLean.bindParams (Source.Ownership.logicalModel primitives) params
          (values.map (Value.rename rename)) right = some right' ∧
        State.RenamedOn rename kept
          (fun y => (∃ param ∈ params, y.name = param.fvarId.name) ∨ live y) left' right' := by
  induction params with
  | nil =>
      intro live values left right left' hst _ hbind
      cases values with
      | nil =>
          obtain rfl : left = left' := Option.some.inj hbind
          exact ⟨right, rfl, hst.mono_live fun y hy => hy.resolve_left (by simp)⟩
      | cons _ _ => exact nomatch (show (none : Option State) = some left' from hbind)
  | cons param params ih =>
      intro live values left right left' hst hvalues hbind
      cases values with
      | nil => exact nomatch (show (none : Option State) = some left' from hbind)
      | cons v vs =>
          obtain ⟨right', hright, hst'⟩ :=
            ih (hst.write_live param.fvarId (hvalues v List.mem_cons_self))
              (fun w hw => hvalues w (List.mem_cons_of_mem _ hw)) hbind
          refine ⟨right', hright, hst'.mono_live fun y hy => ?_⟩
          rcases hy with ⟨p, hp, hname⟩ | hy
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact Or.inr (Or.inl hname)
            · exact Or.inl ⟨p, hp, hname⟩
          · exact Or.inr (Or.inr hy)

/-- Renaming keeps object values. -/
theorem Value.IsObject.rename {value : Value} (h : value.IsObject) (rename : Address → Address) :
    (value.rename rename).IsObject := by
  cases value <;> exact h

/-- Setting an object field commutes with renaming. -/
theorem HeapObject.withObjectField_rename (rename : Address → Address) (object : HeapObject)
    (index : Nat) (value : Value) :
    (object.withObjectField index value).rename rename =
      (object.rename rename).withObjectField index (value.rename rename) := by
  rcases object with ⟨header, payload⟩
  cases payload <;>
    simp [HeapObject.withObjectField, HeapObject.rename, Payload.rename, List.map_set]

/-- Setting a field with kept addresses keeps the kept addresses of an object. -/
theorem HeapObject.SupportIn.withObjectField {kept : Address → Prop} {object : HeapObject}
    (h : object.SupportIn kept) (index : Nat) {value : Value} (hvalue : value.SupportIn kept) :
    (object.withObjectField index value).SupportIn kept := by
  intro r₁ r₂ hr
  rw [HeapObject.withObjectField_rename, HeapObject.withObjectField_rename, h r₁ r₂ hr,
    hvalue r₁ r₂ hr]

/-- An object-field store into a kept object stores the renamed value at the renamed address. -/
theorem State.RenamedOn.objectSet {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right left' : State}
    (hst : State.RenamedOn rename kept live left right) {target value : Value} {index : Nat}
    (htarget : target.SupportIn kept) (hvalue : value.SupportIn kept)
    (hset : ObjectSet target index value left left') :
    ∃ right', ObjectSet (target.rename rename) index (value.rename rename) right right' ∧
      State.RenamedOn rename kept live left' right' := by
  cases hset with
  | constructor hlookup hpayload hindex hobject =>
      have ha := htarget.kept_of_heap
      have hpayload' := congrArg (Payload.rename rename) hpayload
      have hst' := hst.replaceObject ha
        ((hst.heap_support _ _ ha hlookup).withObjectField index hvalue)
      rw [HeapObject.withObjectField_rename] at hst'
      exact ⟨_, .constructor (hst.lookup ha hlookup) hpayload'
        (by rw [List.length_map]; exact hindex) (hobject.rename rename), hst'⟩

/-- Setting a machine-word field commutes with renaming. -/
theorem HeapObject.withUSizeField_rename (rename : Address → Address) (object : HeapObject)
    (index : Nat) (value : UInt64) :
    (object.withUSizeField index value).rename rename =
      (object.rename rename).withUSizeField index value := by
  rcases object with ⟨header, payload⟩
  cases payload <;> simp [HeapObject.withUSizeField, HeapObject.rename, Payload.rename]

/-- Writing scalar bytes commutes with renaming. -/
theorem HeapObject.withScalarBytes_rename (rename : Address → Address) (object : HeapObject)
    (offset : Nat) (bytes : List UInt8) :
    (object.withScalarBytes offset bytes).rename rename =
      (object.rename rename).withScalarBytes offset bytes := by
  rcases object with ⟨header, payload⟩
  cases payload <;> simp [HeapObject.withScalarBytes, HeapObject.rename, Payload.rename]

/-- Changing the tag commutes with renaming. -/
theorem HeapObject.withTag_rename (rename : Address → Address) (object : HeapObject) (tag : Nat) :
    (object.withTag tag).rename rename = (object.rename rename).withTag tag := rfl

/-- A machine-word store into a kept object stores the same word at the renamed address. -/
theorem State.RenamedOn.usizeSet {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right left' : State}
    (hst : State.RenamedOn rename kept live left right) {target value : Value} {index : Nat}
    (htarget : target.SupportIn kept) (hset : USizeSet target index value left left') :
    ∃ right', USizeSet (target.rename rename) index (value.rename rename) right right' ∧
      State.RenamedOn rename kept live left' right' := by
  cases hset with
  | constructor hlookup hpayload hbase hindex =>
      rename_i object address word objectFields usizeFields scalarBytes
      have ha := htarget.kept_of_heap
      have hsupport := hst.heap_support _ _ ha hlookup
      have hst' := hst.replaceObject ha
        (object := object.withUSizeField (index - objectFields.length) word) fun r₁ r₂ hr => by
          rw [HeapObject.withUSizeField_rename, HeapObject.withUSizeField_rename, hsupport r₁ r₂ hr]
      rw [HeapObject.withUSizeField_rename] at hst'
      refine ⟨_, ?_, hst'⟩
      have hset := USizeSet.constructor (index := index) (value := word) (hst.lookup ha hlookup)
        (congrArg (Payload.rename rename) hpayload) (by rw [List.length_map]; exact hbase)
        (by rw [List.length_map]; exact hindex)
      rw [List.length_map] at hset
      exact hset

/-- A scalar store into a kept object stores the same bytes at the renamed address. -/
theorem State.RenamedOn.scalarSet {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right left' : State} {byteOrder : ByteOrder}
    (hst : State.RenamedOn rename kept live left right) {target value : Value}
    {wordIndex offset : Nat} {type : Expr} (htarget : target.SupportIn kept)
    (hset : ScalarSet byteOrder target wordIndex offset value type left left') :
    ∃ right', ScalarSet byteOrder (target.rename rename) wordIndex offset (value.rename rename)
        type right right' ∧ State.RenamedOn rename kept live left' right' := by
  cases hset with
  | constructor hlookup hpayload hindex htype hbytes hbound =>
      rename_i object bytes address scalar objectFields usizeFields scalarBytes
      have ha := htarget.kept_of_heap
      have hsupport := hst.heap_support _ _ ha hlookup
      have hst' := hst.replaceObject ha (object := object.withScalarBytes offset bytes)
        fun r₁ r₂ hr => by
          rw [HeapObject.withScalarBytes_rename, HeapObject.withScalarBytes_rename,
            hsupport r₁ r₂ hr]
      rw [HeapObject.withScalarBytes_rename] at hst'
      exact ⟨_, .constructor (hst.lookup ha hlookup) (congrArg (Payload.rename rename) hpayload)
        (by rw [List.length_map]; exact hindex) htype hbytes hbound, hst'⟩

/-- A tag change of a kept object changes the tag at the renamed address. -/
theorem State.RenamedOn.setTag {rename : Address → Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left right left' : State}
    (hst : State.RenamedOn rename kept live left right) {target : Value} {tag : Nat}
    (htarget : target.SupportIn kept) (hset : SetTag target tag left left') :
    ∃ right', SetTag (target.rename rename) tag right right' ∧
      State.RenamedOn rename kept live left' right' := by
  cases hset with
  | constructor hlookup hpayload =>
      have ha := htarget.kept_of_heap
      have hsupport := hst.heap_support _ _ ha hlookup
      exact ⟨_, .constructor (hst.lookup ha hlookup) (congrArg (Payload.rename rename) hpayload),
        hst.replaceObject ha (object := HeapObject.withTag _ tag) fun r₁ r₂ hr => by
          rw [HeapObject.withTag_rename, HeapObject.withTag_rename, hsupport r₁ r₂ hr]⟩

/-- A let step of the logical model in a renamed state: the right state evaluates the same let
value to the renamed result, and after the binding the bound local is live as well. -/
theorem State.RenamedOn.letStep {primitives : Primitives} (hlets : primitives.LetRenaming)
    {rename : Address → Address} {kept : Address → Prop} {live : FVarId → Prop}
    {left right left' : (Source.Ownership.logicalModel primitives).State} {decl : LetDecl .impure}
    {result : (Source.Ownership.logicalModel primitives).Value}
    (hst : State.RenamedOn rename kept live left right) (hreads : LetValueReadsIn live decl.value)
    (heval : EvalLet (Source.Ownership.logicalModel primitives) left decl.type decl.value left'
      result) :
    ∃ right' kept', (∀ a, kept a → kept' a) ∧
      EvalLet (Source.Ownership.logicalModel primitives) right decl.type decl.value right'
        (Value.rename rename result) ∧
      State.RenamedOn rename kept' (fun y => y.name = decl.fvarId.name ∨ live y)
        ((Source.Ownership.logicalModel primitives).write left' decl.fvarId result)
        ((Source.Ownership.logicalModel primitives).write right' decl.fvarId
          (Value.rename rename result)) := by
  obtain ⟨right', kept', hk, hright, hst', hres⟩ := hst.evalLet hlets hreads heval
  exact ⟨right', kept', hk, hright, hst'.write_live decl.fvarId hres⟩


/-- Two results of the logical model are related by `rename`: both return, the right one the
renamed value of the left one, or both reach `unreachable`, in states renamed on `live` for some
kept addresses that hold those of the returned value. -/
inductive ExecResult.RenamedOn {primitives : Primitives} (rename : Address → Address)
    (live : FVarId → Prop) :
    ExecResult (Source.Ownership.logicalModel primitives) →
      ExecResult (Source.Ownership.logicalModel primitives) → Prop where
  | returned {kept : Address → Prop} {value : Value} {left right : State} :
      State.RenamedOn rename kept live left right → value.SupportIn kept →
      @ExecResult.RenamedOn primitives rename live (.returned value left)
        (.returned (value.rename rename) right)
  | unreachable {kept : Address → Prop} {left right : State} :
      State.RenamedOn rename kept live left right →
      @ExecResult.RenamedOn primitives rename live (.unreachable left) (.unreachable right)

/-- **A run of the logical model renames**: code that reads only `live` locals and jumps only to
join points in `jumps` (`ReadsIn`), run from a state that `rename` relates to a right state on
`live` (`State.RenamedOn`), runs from the right state to the renamed result
(`ExecResult.RenamedOn`), given the renaming laws of the let primitives. The join environment must
give every join point in `jumps` a body with the same property. The theorem holds for every
program, every renaming and every pair of renamed states. -/
theorem Exec.rename {primitives : Primitives} (hlets : primitives.LetRenaming)
    {rename : Address → Address} {live jumps : FVarId → Prop} {joins : JoinEnv}
    {left : (Source.Ownership.logicalModel primitives).State} {code : Code .impure}
    {result : ExecResult (Source.Ownership.logicalModel primitives)}
    (hrun : Exec (Source.Ownership.logicalModel primitives) joins left code result)
    (hjoins : ∀ fvarId decl, jumps fvarId → joins fvarId = some decl →
      ReadsIn live jumps decl.value)
    (hcode : ReadsIn live jumps code) {kept : Address → Prop}
    {right : (Source.Ownership.logicalModel primitives).State}
    (hst : State.RenamedOn rename kept live left right) :
    ∃ result', Exec (Source.Ownership.logicalModel primitives) joins right code result' ∧
      ExecResult.RenamedOn rename live result result' := by
  revert hjoins hcode kept right hst
  induction hrun with
  | letStep hvalue hnext ih =>
      intro hjoins hcode kept right hst
      cases hcode with
      | letStep hletReads hnextReads =>
          obtain ⟨right', kept', -, hright, hst', hres⟩ := hst.evalLet hlets hletReads hvalue
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads (hst'.write _ hres)
          exact ⟨result', .letStep hright hrun, hresult⟩
  | joinPoint hnext ih =>
      intro hjoins hcode kept right hst
      cases hcode with
      | joinPoint hdecl hnextReads =>
          obtain ⟨result', hrun, hresult⟩ := ih (by
            intro fvarId decl' hjump hlookup
            simp only [JoinEnv.insert] at hlookup
            split at hlookup
            · cases hlookup
              exact hdecl
            · exact hjoins fvarId decl' hjump hlookup) hnextReads hst
          exact ⟨result', .joinPoint hrun, hresult⟩
  | jump hjoin hargs hbind hbody ih =>
      intro hjoins hcode kept right hst
      cases hcode with
      | jump hjump hreads =>
          obtain ⟨hargs', hsupport⟩ := hst.evalArgs hreads hargs
          obtain ⟨right', hright, hst'⟩ := hst.bindParams hsupport hbind
          obtain ⟨result', hrun, hresult⟩ := ih hjoins (hjoins _ _ hjump hjoin) hst'
          exact ⟨result', .jump hjoin hargs' hright hrun, hresult⟩
  | cases hdiscr htag hselect hbody ih =>
      intro hjoins hcode kept right hst
      cases hcode with
      | cases hlive halts =>
          obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hselect
          obtain ⟨hdiscr', hsupport⟩ := hst.read_live hlive hdiscr
          obtain ⟨result', hrun, hresult⟩ := ih hjoins (halts alt hmem) hst
          exact ⟨result', .cases hdiscr'
            ((Runtime.Value.readTag?_congr (hst.caseTag?_rename hsupport) _).trans htag) hselect
            hrun, hresult⟩
  | «return» hvalue =>
      intro hjoins hcode kept right hst
      cases hcode with
      | «return» hlive =>
          obtain ⟨hvalue', hsupport⟩ := hst.read_live hlive hvalue
          exact ⟨_, .return hvalue', .returned hst hsupport⟩
  | unreachable =>
      intro hjoins hcode kept right hst
      exact ⟨_, .unreachable, .unreachable hst⟩
  | objectSet hobject hvalue hset hnext ih =>
      intro hjoins hcode kept right hst
      cases hcode with
      | objectSet hobjectReads hargReads hnextReads =>
          obtain ⟨hobject', htarget⟩ := hst.read_live hobjectReads hobject
          obtain ⟨hvalue', hsupport⟩ := hst.evalArg hargReads hvalue
          obtain ⟨right', hright, hst'⟩ := hst.objectSet htarget hsupport hset
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hst'
          exact ⟨result', .objectSet hobject' hvalue' hright hrun, hresult⟩
  | usizeSet hobject hvalue hset hnext ih =>
      intro hjoins hcode kept right hst
      cases hcode with
      | usizeSet hobjectReads hvalueReads hnextReads =>
          obtain ⟨hobject', htarget⟩ := hst.read_live hobjectReads hobject
          obtain ⟨hvalue', -⟩ := hst.read_live hvalueReads hvalue
          obtain ⟨right', hright, hst'⟩ := hst.usizeSet htarget hset
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hst'
          exact ⟨result', .usizeSet hobject' hvalue' hright hrun, hresult⟩
  | scalarSet hobject hvalue hset hnext ih =>
      intro hjoins hcode kept right hst
      cases hcode with
      | scalarSet hobjectReads hvalueReads hnextReads =>
          obtain ⟨hobject', htarget⟩ := hst.read_live hobjectReads hobject
          obtain ⟨hvalue', -⟩ := hst.read_live hvalueReads hvalue
          obtain ⟨right', hright, hst'⟩ := hst.scalarSet htarget hset
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hst'
          exact ⟨result', .scalarSet hobject' hvalue' hright hrun, hresult⟩
  | setTag hobject hset hnext ih =>
      intro hjoins hcode kept right hst
      cases hcode with
      | setTag hobjectReads hnextReads =>
          obtain ⟨hobject', htarget⟩ := hst.read_live hobjectReads hobject
          obtain ⟨right', hright, hst'⟩ := hst.setTag htarget hset
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hst'
          exact ⟨result', .setTag hobject' hright hrun, hresult⟩
  | increment hvalue hinc hnext ih =>
      intro hjoins hcode kept right hst
      cases hcode with
      | increment hreads hnextReads =>
          obtain ⟨hvalue', -⟩ := hst.read_live hreads hvalue
          have hinc : _ = _ := hinc
          subst hinc
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hst
          exact ⟨result', .increment hvalue' rfl hrun, hresult⟩
  | decrement hvalue hdec hnext ih =>
      intro hjoins hcode kept right hst
      cases hcode with
      | decrement hreads hnextReads =>
          obtain ⟨hvalue', -⟩ := hst.read_live hreads hvalue
          have hdec : _ = _ := hdec
          subst hdec
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hst
          exact ⟨result', .decrement hvalue' rfl hrun, hresult⟩
  | delete hvalue hdelete hnext ih =>
      intro hjoins hcode kept right hst
      cases hcode with
      | delete hreads hnextReads =>
          obtain ⟨hvalue', -⟩ := hst.read_live hreads hvalue
          have hdelete : _ = _ := hdelete
          subst hdelete
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hst
          exact ⟨result', .delete hvalue' rfl hrun, hresult⟩

/-- The inverse of `reuseRename cell next` away from `cell`: `cell` goes back to `next`, the
addresses at or above `next` go up by one, and the others are kept. -/
def reuseUnrename (cell next address : Address) : Address :=
  if address = cell then next else if next ≤ address then address + 1 else address

/-- `reuseUnrename` undoes `reuseRename` at every address but `cell`, for `cell < next`. -/
theorem reuseUnrename_reuseRename {cell next address : Nat} (hcell : cell < next)
    (hne : address ≠ cell) :
    reuseUnrename cell next (reuseRename cell next address) = address := by
  unfold reuseRename reuseUnrename
  by_cases h₁ : address = next
  · subst h₁
    simp
  · by_cases h₂ : next < address
    · have h₃ : address - 1 ≠ cell := by omega
      have h₄ : next ≤ address - 1 := by omega
      simp only [h₁, h₂, h₃, h₄, ↓reduceIte]
      exact Nat.sub_add_cancel (Nat.one_le_of_lt h₂)
    · have h₄ : ¬ next ≤ address := by omega
      simp only [h₁, h₂, hne, h₄, ↓reduceIte]

/-- `state` with the object at `next` moved to `cell`: the locals and the objects are renamed by
`reuseRename cell next`, the object at `cell` is the renamed one from `next`, the objects above
`next` move down by one address, and the next free address is `next`. -/
def State.reuseMoved (cell next : Address) (state : State) : State where
  locals y := (state.locals y).map (Value.rename (reuseRename cell next))
  heap address := (state.heap (reuseUnrename cell next address)).map
    (HeapObject.rename (reuseRename cell next))
  next := next

/-- A state whose last allocation, at `next` (`left.next = next + 1`), moves to an address
`cell` below `next` (`State.reuseMoved`) is renamed by `reuseRename cell next`, on every set
`kept` of addresses below `left.next` without `cell` that holds the addresses of the live locals
and of the kept objects. -/
theorem State.RenamedOn.reuseMoved {cell next : Address} {kept : Address → Prop}
    {live : FVarId → Prop} {left : State} (hcell : cell < next) (hnext : left.next = next + 1)
    (hkept : ¬ kept cell)
    (hread : ∀ y value, live y → left.read y = some value → value.SupportIn kept)
    (hheap : ∀ address object, kept address → left.heap address = some object →
      object.SupportIn kept)
    (hbelow : ∀ address, kept address → address < left.next) :
    State.RenamedOn (reuseRename cell next) kept live left (left.reuseMoved cell next) where
  read_eq _ _ := rfl
  read_support := hread
  heap_eq address ha := by
    show (left.heap (reuseUnrename cell next (reuseRename cell next address))).map _ = _
    rw [reuseUnrename_reuseRename hcell fun h => hkept (h ▸ ha)]
  heap_support := hheap
  injective a b ha hb h := by
    rw [← reuseUnrename_reuseRename hcell (fun h => hkept (h ▸ ha)) (address := a),
      ← reuseUnrename_reuseRename hcell (fun h => hkept (h ▸ hb)) (address := b), h]
  kept_below := hbelow
  image_below address ha := by
    have h : address < next + 1 := hnext ▸ hbelow address ha
    show reuseRename cell next address < next
    by_cases h₁ : address = next
    · rw [h₁, reuseRename_self]
      exact hcell
    · have h₂ := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) h₁
      rw [reuseRename_of_lt h₂]
      exact h₂
  next_eq k := by
    rw [hnext]
    exact reuseRename_add_one cell next k

/-- The write of a local commutes with `State.reuseMoved`, which renames the written value. -/
theorem State.reuseMoved_write (cell next : Address) (state : State) (fvarId : Lean.FVarId)
    (value : Value) :
    (state.write fvarId value).reuseMoved cell next =
      (state.reuseMoved cell next).write fvarId (value.rename (reuseRename cell next)) := by
  simp only [State.reuseMoved, State.write, State.mk.injEq, and_true]
  funext y
  split <;> rfl

/-- Among values whose heap addresses are at most `next`, the renaming `reuseRename cell next`
keeps the owners of every address other than `cell` and `next`. -/
theorem ownedAddressCount_map_reuseRename_of_ne {cell next address : Address}
    (hcell : address ≠ cell) (hnext : address ≠ next) :
    ∀ {values : List Value}, (∀ source, Value.heap source ∈ values → source ≤ next) →
      ownedAddressCount address (values.map (Value.rename (reuseRename cell next))) =
        ownedAddressCount address values
  | [], _ => rfl
  | value :: values, hvalues => by
      rw [List.map_cons, ownedAddressCount_cons, ownedAddressCount_cons,
        ownedAddressCount_map_reuseRename_of_ne hcell hnext
          fun source hsource => hvalues source (List.mem_cons_of_mem _ hsource)]
      congr 1
      cases value with
      | heap source =>
          have hsource := hvalues source List.mem_cons_self
          by_cases hsn : source = next
          · rw [hsn]
            simp [Value.rename, Value.ownedAddressCount, Ne.symm hcell, Ne.symm hnext]
          · rw [Value.rename, reuseRename_of_lt (Nat.lt_of_le_of_ne hsource hsn)]
      | tagged _ => rfl
      | scalar _ => rfl

/-- Among values whose heap addresses are at most `next`, for `cell < next`, the renaming
`reuseRename cell next` gives `cell` the owners of `cell` and those of `next`. -/
theorem ownedAddressCount_map_reuseRename_cell {cell next : Address} (hcell : cell < next) :
    ∀ {values : List Value}, (∀ source, Value.heap source ∈ values → source ≤ next) →
      ownedAddressCount cell (values.map (Value.rename (reuseRename cell next))) =
        ownedAddressCount cell values + ownedAddressCount next values
  | [], _ => rfl
  | value :: values, hvalues => by
      rw [List.map_cons, ownedAddressCount_cons, ownedAddressCount_cons, ownedAddressCount_cons,
        ownedAddressCount_map_reuseRename_cell hcell
          fun source hsource => hvalues source (List.mem_cons_of_mem _ hsource)]
      have hhead : (value.rename (reuseRename cell next)).ownedAddressCount cell =
          value.ownedAddressCount cell + value.ownedAddressCount next := by
        cases value with
        | heap source =>
            have hsource := hvalues source List.mem_cons_self
            by_cases hsn : source = next
            · rw [hsn]
              simp [Value.rename, Value.ownedAddressCount, Nat.ne_of_gt hcell]
            · rw [Value.rename, reuseRename_of_lt (Nat.lt_of_le_of_ne hsource hsn)]
              simp [Value.ownedAddressCount, hsn]
        | tagged _ => rfl
        | scalar _ => rfl
      rw [hhead]
      omega

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

open Lean CertiLean.Runtime

/-- `RelOutside dead` is preserved when a variable is bound to the same value in both states. -/
theorem RelOutside.write {dead : List Name} {logical counted : Runtime.State}
    (hrel : RelOutside dead logical counted) (fvarId : FVarId) (value : Runtime.Value) :
    RelOutside dead (logical.write fvarId value) (counted.write fvarId value) where
  objects := hrel.objects
  read y hy := by
    by_cases hname : y.name = fvarId.name
    · simp [Runtime.State.read, Runtime.State.write, hname]
    · rw [Runtime.State.read_write_of_name_ne _ _ _ _ hname,
        Runtime.State.read_write_of_name_ne _ _ _ _ hname]
      exact hrel.read y hy
  next := hrel.next

/-- The premises of `RelOutside.reuse_allocate` relate the moved logical state, in which the
allocation at `logical.next` sits at `cell` (`State.reuseMoved`), to the counted state after the
stores into `cell` at the same addresses: `RelOutside dead`. -/
theorem RelOutside.reuse_moved {dead : List Name}
    {logical logical' counted counted' : Runtime.State} {cell : Address}
    {reused allocated : HeapObject} (hrel : RelOutside dead logical counted)
    (hbelow : BelowNext dead logical) (hstores : CellStores cell counted counted')
    (hreused : counted'.heap cell = some reused)
    (halloc : Allocation dead logical logical' allocated)
    (hfields : ∃ children, allocated.payload.synchronousChildren? = some children ∧
      ∀ value ∈ children, value.Below logical.next)
    (hmatch : ∃ references, allocated = reused.withReferences references) :
    RelOutside dead (logical'.reuseMoved cell logical.next) counted' := by
  obtain ⟨hlocals, hnext, hother⟩ := hstores.frame
  refine ⟨fun address object hlookup => ?_, fun y hy => ?_, ?_⟩
  · by_cases hcell : address = cell
    · subst hcell
      rw [hreused] at hlookup
      cases hlookup
      obtain ⟨children, hchildren, hfixed⟩ := hfields
      obtain ⟨references, rfl⟩ := hmatch
      refine ⟨references, ?_⟩
      show (logical'.heap (reuseUnrename address logical.next address)).map _ = _
      rw [show reuseUnrename address logical.next address = logical.next by
        simp [reuseUnrename], halloc.lookup, Option.map_some,
        HeapObject.rename_eq_self hchildren fun value hvalue =>
          Value.rename_reuseRename_of_below (hfixed value hvalue)]
    · rw [hother address hcell] at hlookup
      obtain ⟨references, hlogical⟩ := hrel.objects address object hlookup
      have hlt := hbelow.heap address _ hlogical
      obtain ⟨children, hchildren, hfixed⟩ := hbelow.children address _ hlogical
      refine ⟨references, ?_⟩
      show (logical'.heap (reuseUnrename cell logical.next address)).map _ = _
      have hun : reuseUnrename cell logical.next address = address := by
        have : ¬ logical.next ≤ address := Nat.not_le_of_lt hlt
        simp [reuseUnrename, hcell, this]
      rw [hun, halloc.other address (Nat.ne_of_lt hlt), hlogical, Option.map_some,
        HeapObject.rename_eq_self hchildren fun value hvalue =>
          Value.rename_reuseRename_of_below (hfixed value hvalue)]
  · change counted'.locals y = (logical'.locals y).map _
    rw [hlocals]
    change counted.read y = (logical'.read y).map _
    rw [hrel.read y hy, halloc.read y hy]
    cases hread : logical.read y with
    | none => rfl
    | some value =>
      simp [Value.rename_reuseRename_of_below (hbelow.locals y value hy hread)]
  · rw [hnext, hrel.next]
    rfl

/-- The tokens of a checker state in the moved state (`State.reuseMoved`) are the renamed tokens. -/
theorem tokensOf_reuseMoved (cell next : Address) (logical : Runtime.State) :
    ∀ state : Ownership.State, tokensOf (logical.reuseMoved cell next) state =
      (tokensOf logical state).map (Value.rename (reuseRename cell next))
  | [] => rfl
  | (x, var) :: rest => by
      rw [tokensOf_cons, tokensOf_cons, tokensOf_reuseMoved cell next logical rest, List.map_append]
      congr 1
      unfold varTokens Runtime.State.read
      simp only [Runtime.State.reuseMoved]
      cases logical.locals x with
      | none => rfl
      | some value => simp [List.map_replicate]

/-- `Holds` at the target of a reuse reached by an allocation at `next` while the reuse cell
`cell` (count 1, its token in the frame) is still present passes to the moved logical state
(`State.reuseMoved cell next`) and a counted state related to it (`Rel`) that holds at `cell` an
object with the payload and the count of the allocated one, at the other addresses below `next`
the objects before, and nothing from `next` on (`HeapBelowNext` with `next`): the same frame
without the token of `cell`, and no reuse cells. -/
theorem Holds.reuse_moved {state : Ownership.State} {frame : List Runtime.Value}
    {cell next : Address} {logical counted counted' : Runtime.State}
    {old allocated reused : HeapObject}
    (h : Holds state (.heap cell :: frame) [cell] logical counted)
    (hcell : cell < next) (hnext : counted.next = next + 1)
    (hold : counted.heap cell = some old)
    (hexclusive : old.header.references = .singleThreaded 1)
    (hallocated : counted.heap next = some allocated)
    (hreused : counted'.heap cell = some reused)
    (hpayload : reused.payload = allocated.payload)
    (hreferences : reused.header.references = allocated.header.references)
    (hother : ∀ address, address ≠ cell → address < next →
      counted'.heap address = counted.heap address)
    (hrel : Rel (logical.reuseMoved cell next) counted') (hbelow : counted'.HeapBelowNext)
    (hframe : ∀ value ∈ frame, value.Below next) :
    Holds state frame [] (logical.reuseMoved cell next) counted' := by
  have hnext' : counted'.next = next := hrel.next
  have hne : next ≠ cell := Nat.ne_of_gt hcell
  have htokens : ∀ source, Value.heap source ∈ tokensOf logical state → source ≤ next := by
    intro source hsource
    obtain ⟨object, hobject⟩ :=
      Option.isSome_iff_exists.mp (h.live source (List.mem_append_left _ hsource))
    have hlt : source < counted.next := h.below source object hobject
    rw [hnext] at hlt
    exact Nat.le_of_lt_succ hlt
  -- The edges of the counted state are those of `counted` outside `cell`.
  have hedges : ∀ target, counted'.heapOwnedCountExcept [] target =
      counted.heapOwnedCountExcept [cell] target := by
    intro target
    have hcongr : ∀ bound, bound ≤ next →
        counted'.heap.ownedCountUpToExcept [cell] bound target =
          counted.heap.ownedCountUpToExcept [cell] bound target := by
      intro bound
      induction bound with
      | zero => intro _; rfl
      | succ bound ih =>
          intro hle
          simp only [Heap.ownedCountUpToExcept, ih (Nat.le_of_succ_le hle)]
          split
          · rfl
          · next hmem =>
              have hbound : bound ≠ cell := fun h => hmem (h ▸ List.mem_singleton_self _)
              simp only [Heap.ownedContribution, hother bound hbound hle]
    have hcontribution : counted'.heap.ownedContribution cell target =
        counted.heap.ownedContribution next target := by
      simp only [Heap.ownedContribution, hreused, hallocated, HeapObject.synchronousOwnedCount,
        hpayload]
    have hsucc : counted.heap.ownedCountUpToExcept [cell] (next + 1) target =
        counted.heap.ownedCountUpToExcept [cell] next target +
          counted.heap.ownedContribution next target := by
      simp only [Heap.ownedCountUpToExcept, List.mem_singleton, hne, ↓reduceIte]
    simp only [State.heapOwnedCountExcept, hnext', hnext]
    rw [Heap.ownedCountUpToExcept_cons counted'.heap [] cell next target hcell
      List.not_mem_nil, hcongr next (Nat.le_refl _), hcontribution, hsucc, Nat.add_comm]
  refine ⟨hrel, hbelow, fun address object references hlookup hcount => ?_,
    fun address hmem => ?_, h.nodup⟩
  · rw [tokensOf_reuseMoved, ownedAddressCount_append, hedges]
    by_cases haddress : address = cell
    · subst haddress
      rw [hreused] at hlookup
      cases hlookup
      have hc := h.covers address old 1 hold (by rw [hexclusive]; rfl)
      have hn := h.covers next allocated references hallocated (by rw [← hreferences]; exact hcount)
      rw [ownedAddressCount_map_reuseRename_cell hcell htokens]
      simp only [ownedAddressCount_append, ownedAddressCount_cons, Value.ownedAddressCount,
        ↓reduceIte, ownedAddressCount_nil] at hc hn ⊢
      omega
    · have hlt : address < next := hnext' ▸ hbelow address object hlookup
      have hlookup' : counted.heap address = some object := (hother address haddress hlt) ▸ hlookup
      have ha := h.covers address object references hlookup' hcount
      rw [ownedAddressCount_map_reuseRename_of_ne haddress (Nat.ne_of_lt hlt) htokens]
      simp only [ownedAddressCount_append, ownedAddressCount_cons, Value.ownedAddressCount,
        ownedAddressCount_nil, Ne.symm haddress, ↓reduceIte] at ha ⊢
      omega
  · have hpresent : ∀ source, source ≠ cell → source < next →
        Value.heap source ∈ tokensOf logical state ++ .heap cell :: frame →
          (counted'.heap source).isSome := fun source hsource hlt hmem' => by
      rw [hother source hsource hlt]
      exact h.live source hmem'
    rcases List.mem_append.mp hmem with htoken | hframe'
    · rw [tokensOf_reuseMoved] at htoken
      obtain ⟨value, hvalue, hrename⟩ := List.mem_map.mp htoken
      cases value with
      | heap source =>
          have hsource := htokens source hvalue
          simp only [Value.rename, Value.heap.injEq] at hrename
          subst hrename
          by_cases hsn : source = next
          · subst hsn
            simp [hreused]
          · have hlt : source < next := Nat.lt_of_le_of_ne hsource hsn
            rw [reuseRename_of_lt hlt]
            by_cases hsc : source = cell
            · subst hsc
              simp [hreused]
            · exact hpresent source hsc hlt (List.mem_append_left _ hvalue)
      | tagged _ => cases hrename
      | scalar _ => cases hrename
    · have hlt := hframe _ hframe' address rfl
      by_cases hac : address = cell
      · subst hac
        simp [hreused]
      · exact hpresent address hac hlt (List.mem_append_right _ (List.mem_cons_of_mem _ hframe'))

/-- After an `Allocation` at `logical.next` from a state whose objects have their synchronous
children below `logical.next` (`BelowNext`), of an object whose children lie below it too, the
renaming `reuseRename cell logical.next` of a reuse fixes the object fields of every constructor
object: no object field points at the allocation or above it. -/
theorem Allocation.objectFields_reuseRename {dead : List Name} {logical logical' : Runtime.State}
    {allocated : HeapObject} {cell : Address} (halloc : Allocation dead logical logical' allocated)
    (hbelow : BelowNext dead logical)
    (hallocated : ∃ children, allocated.payload.synchronousChildren? = some children ∧
      ∀ value ∈ children, value.Below logical.next)
    {address : Address} {object : HeapObject} {objectFields : List Runtime.Value}
    {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (hlookup : logical'.heap address = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes) :
    objectFields.map (Value.rename (reuseRename cell logical.next)) = objectFields := by
  have hchildren : ∃ children, object.payload.synchronousChildren? = some children ∧
      ∀ value ∈ children, value.Below logical.next := by
    by_cases ha : address = logical.next
    · subst ha
      rw [halloc.lookup] at hlookup
      cases hlookup
      exact hallocated
    · rw [halloc.other address ha] at hlookup
      exact hbelow.children address object hlookup
  obtain ⟨children, hsome, hchildren⟩ := hchildren
  simp only [hpayload, Payload.synchronousChildren?, Option.some.injEq] at hsome
  subst hsome
  exact Value.map_rename_eq_self fun value hvalue =>
    Value.rename_reuseRename_of_below (hchildren value hvalue)

/-- `VarHolds` passes to the moved logical state (`State.reuseMoved cell next`) and the renamed
value, for a counted state `counted'` with the next address `next` that holds at `cell` an object
with the tag, the payload and the count of the allocation at `next` and the old objects at the
other addresses below `next`: when the record points at nothing in `cell` (no constructor of the
value `.heap cell`, no field or slot of an origin that reads `.heap cell`), the renaming keeps the
object fields of the objects outside `cell`, and the old object at `cell` is counted. -/
theorem VarHolds.reuse_moved {keys : List FVarId} {logical counted counted' : Runtime.State}
    {var : Var} {value : Runtime.Value} {cell next : Address} {allocated reused : HeapObject}
    (h : VarHolds byteOrder keys logical counted var value)
    (hbelow : counted.HeapBelowNext) (hcell : cell < next) (hnext : counted.next = next + 1)
    (hnext' : counted'.next = next) (hallocated : counted.heap next = some allocated)
    (hreused : counted'.heap cell = some reused) (htag : reused.header.tag = allocated.header.tag)
    (hpayload : reused.payload = allocated.payload)
    (hreferences : reused.header.references = allocated.header.references)
    (hother : ∀ address, address ≠ cell → address < next →
      counted'.heap address = counted.heap address)
    (hfields : ∀ address object objectFields usizeFields scalarBytes, address ≠ cell →
      counted.heap address = some object →
      object.payload = .constructor objectFields usizeFields scalarBytes →
      objectFields.map (Value.rename (reuseRename cell next)) = objectFields)
    (hcounted : ∀ object, counted.heap cell = some object →
      object.header.references ≠ .uncounted)
    (hctor : ∀ info, var.ctor? = some info → info.isRef = true → value ≠ .heap cell)
    (hfield : ∀ origin index, var.field? = some (origin, index) →
      logical.read origin ≠ some (.heap cell))
    (hslot : ∀ origin slot, var.slot? = some (origin, slot) →
      logical.read origin ≠ some (.heap cell)) :
    VarHolds byteOrder keys (logical.reuseMoved cell next) counted' var
      (value.rename (reuseRename cell next)) := by
  -- An address below `counted.next` other than `cell` goes below `next`, to an object with the
  -- same tag, payload and count.
  have hmoved : ∀ address, address ≠ cell → address < counted.next →
      reuseRename cell next address < counted'.next ∧
        (∀ object', counted'.heap (reuseRename cell next address) = some object' →
          ∃ object, counted.heap address = some object ∧ object'.header.tag = object.header.tag ∧
            object'.payload = object.payload ∧
              object'.header.references = object.header.references) ∧
        (∀ object, counted.heap address = some object →
          ∃ object', counted'.heap (reuseRename cell next address) = some object' ∧
            object'.header.references = object.header.references) := by
    intro address hne hlt
    rw [hnext] at hlt
    by_cases han : address = next
    · subst han
      rw [reuseRename_self, hnext', hreused]
      refine ⟨hcell, fun object' hlookup => ?_, fun object hlookup => ?_⟩
      · cases hlookup
        exact ⟨allocated, hallocated, htag, hpayload, hreferences⟩
      · rw [hallocated] at hlookup
        cases hlookup
        exact ⟨reused, rfl, hreferences⟩
    · have hlt' : address < next := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) han
      rw [reuseRename_of_lt hlt', hnext', hother address hne hlt']
      exact ⟨hlt', fun object' hlookup => ⟨object', hlookup, rfl, rfl, rfl⟩,
        fun object hlookup => ⟨object, hlookup, rfl⟩⟩
  -- A field of a present object outside `cell` is kept by the renaming.
  have hkeep : ∀ (address : Address) (object : HeapObject) (objectFields : List Runtime.Value)
      usizeFields scalarBytes (index : Nat) (field : Runtime.Value),
      address ≠ cell → counted.heap address = some object →
      object.payload = .constructor objectFields usizeFields scalarBytes →
      objectFields[index]? = some field → field.rename (reuseRename cell next) = field := by
    intro address object objectFields usizeFields scalarBytes index field hne hlookup hp hindex
    have hmap := congrArg (·[index]?)
      (hfields address object objectFields usizeFields scalarBytes hne hlookup hp)
    simp only [List.getElem?_map, hindex, Option.map_some] at hmap
    exact Option.some.inj hmap
  -- A slot holds a scalar, which the renaming keeps; a slot depends only on the payload.
  have hslotRename : ∀ {object : HeapObject} {slot : Slot} {value : Runtime.Value},
      SlotValue byteOrder object slot value → value.rename (reuseRename cell next) = value := by
    intro object slot value hslotValue
    cases slot with
    | usize i =>
        obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hslotValue
        rfl
    | scalar i offset type =>
        obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := hslotValue
        rfl
  have hslotPayload : ∀ {object object' : HeapObject} {slot : Slot} {value : Runtime.Value},
      object'.payload = object.payload → SlotValue byteOrder object slot value →
        SlotValue byteOrder object' slot value := by
    intro object object' slot value hp hslotValue
    cases slot <;> simpa only [SlotValue, hp] using hslotValue
  refine ⟨fun hkind address hvalue => ?_, fun origin index hfield' => ?_,
    fun info hctor' hisRef => ?_, fun origin slot hslot' => ?_⟩
  · obtain ⟨source, rfl, rfl⟩ := Value.rename_eq_heap hvalue
    obtain ⟨object, hlookup, hrefs⟩ := h.noCounted hkind source rfl
    have hne : source ≠ cell := fun hsc => hcounted object (hsc ▸ hlookup) hrefs
    obtain ⟨object', hlookup', hrefs'⟩ :=
      (hmoved source hne (hbelow source object hlookup)).2.2 object hlookup
    exact ⟨object', hlookup', hrefs'.trans hrefs⟩
  · obtain ⟨hkey, address, horigin, hlt, hobject⟩ := h.field origin index hfield'
    have hne : address ≠ cell := fun hac =>
      hfield origin index hfield' (by rw [← hac]; exact horigin)
    refine ⟨hkey, reuseRename cell next address, by
      show (logical.read origin).map _ = _
      rw [horigin]; rfl, (hmoved address hne hlt).1, fun object' hlookup' => ?_⟩
    obtain ⟨object, hlookup, -, hp, -⟩ := (hmoved address hne hlt).2.1 object' hlookup'
    obtain ⟨objectFields, usizeFields, scalarBytes, hpayload', hindex⟩ := hobject object hlookup
    refine ⟨objectFields, usizeFields, scalarBytes, hp.trans hpayload', ?_⟩
    rw [hkeep address object objectFields usizeFields scalarBytes index value hne hlookup hpayload'
      hindex]
    exact hindex
  · obtain ⟨address, rfl, hlt, hobject⟩ := h.ctor info hctor' hisRef
    have hne : address ≠ cell := fun hac => hctor info hctor' hisRef (by rw [hac])
    refine ⟨reuseRename cell next address, rfl, (hmoved address hne hlt).1,
      fun object' hlookup' => ?_⟩
    obtain ⟨object, hlookup, ht, hp, -⟩ := (hmoved address hne hlt).2.1 object' hlookup'
    obtain ⟨htag', objectFields, usizeFields, scalarBytes, hpayload', hlengths⟩ :=
      hobject object hlookup
    exact ⟨ht.trans htag', objectFields, usizeFields, scalarBytes, hp.trans hpayload', hlengths⟩
  · obtain ⟨hkey, address, horigin, hlt, hobject⟩ := h.slot origin slot hslot'
    have hne : address ≠ cell := fun hac => hslot origin slot hslot' (by rw [← hac]; exact horigin)
    refine ⟨hkey, reuseRename cell next address, by
      show (logical.read origin).map _ = _
      rw [horigin]; rfl, (hmoved address hne hlt).1, fun object' hlookup' => ?_⟩
    obtain ⟨object, hlookup, -, hp, -⟩ := (hmoved address hne hlt).2.1 object' hlookup'
    have hslotValue := hobject object hlookup
    rw [hslotRename hslotValue]
    exact hslotPayload hp hslotValue

/-- `Values` passes to the moved logical state under the premises of `VarHolds.reuse_moved`, when
no record of `state` points at anything in `cell`. -/
theorem Values.reuse_moved {state : Ownership.State} {logical counted counted' : Runtime.State}
    {cell next : Address} {allocated reused : HeapObject}
    (h : Values byteOrder state logical counted)
    (hbelow : counted.HeapBelowNext) (hcell : cell < next) (hnext : counted.next = next + 1)
    (hnext' : counted'.next = next) (hallocated : counted.heap next = some allocated)
    (hreused : counted'.heap cell = some reused) (htag : reused.header.tag = allocated.header.tag)
    (hpayload : reused.payload = allocated.payload)
    (hreferences : reused.header.references = allocated.header.references)
    (hother : ∀ address, address ≠ cell → address < next →
      counted'.heap address = counted.heap address)
    (hfields : ∀ address object objectFields usizeFields scalarBytes, address ≠ cell →
      counted.heap address = some object →
      object.payload = .constructor objectFields usizeFields scalarBytes →
      objectFields.map (Value.rename (reuseRename cell next)) = objectFields)
    (hcounted : ∀ object, counted.heap cell = some object →
      object.header.references ≠ .uncounted)
    (hstale : ∀ entry ∈ state, ∀ value, logical.read entry.1 = some value →
      (∀ info, entry.2.ctor? = some info → info.isRef = true → value ≠ .heap cell) ∧
      (∀ origin index, entry.2.field? = some (origin, index) →
        logical.read origin ≠ some (.heap cell)) ∧
      (∀ origin slot, entry.2.slot? = some (origin, slot) →
        logical.read origin ≠ some (.heap cell))) :
    Values byteOrder state (logical.reuseMoved cell next) counted' := by
  intro entry hmem value' hread
  have hread' : (logical.read entry.1).map (Value.rename (reuseRename cell next)) = some value' :=
    hread
  cases hvalue : logical.read entry.1 with
  | none => rw [hvalue] at hread'; cases hread'
  | some value =>
      rw [hvalue] at hread'
      obtain rfl := Option.some.inj hread'
      obtain ⟨hctor, hfield, hslot⟩ := hstale entry hmem value hvalue
      exact (h entry hmem value hvalue).reuse_moved hbelow hcell hnext hnext' hallocated hreused
        htag hpayload hreferences hother hfields hcounted hctor hfield hslot

/-- `Tracks` with the reuse cell `cell` (count 1, its token in the frame) passes to the moved
logical state and a counted state related to it that holds at `cell` an object with the tag, the
payload and the count of the allocation at `next`, the old objects at the other addresses below
`next` and nothing from `next` on, with the same frame and no reuse cells (`Holds.reuse_moved`,
`Values.reuse_moved`), when the frame lies below `next`, the renaming keeps the object fields
outside `cell`, and no record of `state` points at anything in `cell`. -/
theorem Tracks.reuse_moved {state : Ownership.State} {frame : List Runtime.Value}
    {cell next : Address} {logical counted counted' : Runtime.State}
    {old allocated reused : HeapObject}
    (h : Tracks byteOrder state (.heap cell :: frame) [cell] logical counted)
    (hcell : cell < next) (hnext : counted.next = next + 1)
    (hold : counted.heap cell = some old)
    (hexclusive : old.header.references = .singleThreaded 1)
    (hallocated : counted.heap next = some allocated)
    (hreused : counted'.heap cell = some reused) (htag : reused.header.tag = allocated.header.tag)
    (hpayload : reused.payload = allocated.payload)
    (hreferences : reused.header.references = allocated.header.references)
    (hother : ∀ address, address ≠ cell → address < next →
      counted'.heap address = counted.heap address)
    (hrel : Rel (logical.reuseMoved cell next) counted') (hbelow : counted'.HeapBelowNext)
    (hframe : ∀ value ∈ frame, value.Below next)
    (hfields : ∀ address object objectFields usizeFields scalarBytes, address ≠ cell →
      counted.heap address = some object →
      object.payload = .constructor objectFields usizeFields scalarBytes →
      objectFields.map (Value.rename (reuseRename cell next)) = objectFields)
    (hstale : ∀ entry ∈ state, ∀ value, logical.read entry.1 = some value →
      (∀ info, entry.2.ctor? = some info → info.isRef = true → value ≠ .heap cell) ∧
      (∀ origin index, entry.2.field? = some (origin, index) →
        logical.read origin ≠ some (.heap cell)) ∧
      (∀ origin slot, entry.2.slot? = some (origin, slot) →
        logical.read origin ≠ some (.heap cell))) :
    Tracks byteOrder state frame [] (logical.reuseMoved cell next) counted' :=
  { toHolds := h.toHolds.reuse_moved hcell hnext hold hexclusive hallocated hreused hpayload
      hreferences hother hrel hbelow hframe
    values := h.values.reuse_moved h.below hcell hnext hrel.next hallocated hreused htag hpayload
      hreferences hother hfields
      (fun object hobject huncounted => by
        rw [hold] at hobject
        cases hobject
        rw [hexclusive] at huncounted
        cases huncounted)
      hstale }

/-- The premise `hstale` of `Values.reuse_moved` from the checker state: when `origin` is the only
variable of `state` that reads `.heap cell`, its record has no constructor, and no record of
`state` is a field or a slot of `origin`, no record of `state` points at anything in `cell`. -/
theorem Values.not_cell {state : Ownership.State} {logical counted : Runtime.State}
    {cell : Address} {origin : FVarId} (h : Values byteOrder state logical counted)
    (halias : ∀ entry ∈ state, logical.read entry.1 = some (.heap cell) → entry.1 = origin)
    (hctor : ∀ entry ∈ state, entry.1 = origin → entry.2.ctor? = none)
    (hfield : ∀ entry ∈ state, ∀ index, entry.2.field? ≠ some (origin, index))
    (hslot : ∀ entry ∈ state, ∀ slot, entry.2.slot? ≠ some (origin, slot)) :
    ∀ entry ∈ state, ∀ value, logical.read entry.1 = some value →
      (∀ info, entry.2.ctor? = some info → info.isRef = true → value ≠ .heap cell) ∧
      (∀ source index, entry.2.field? = some (source, index) →
        logical.read source ≠ some (.heap cell)) ∧
      (∀ source slot, entry.2.slot? = some (source, slot) →
        logical.read source ≠ some (.heap cell)) := by
  -- A variable of `state` that reads `.heap cell` is `origin`.
  have hkey : ∀ source, source ∈ state.map (·.1) → logical.read source = some (.heap cell) →
      source = origin := by
    intro source hsource hread
    obtain ⟨entry, hmem, rfl⟩ := List.mem_map.mp hsource
    exact halias entry hmem hread
  intro entry hmem value hread
  refine ⟨fun info hinfo _ hvalue => ?_, fun source index hsource hcell => ?_,
    fun source slot hsource hcell => ?_⟩
  · subst hvalue
    rw [hctor entry hmem (halias entry hmem hread)] at hinfo
    cases hinfo
  · obtain ⟨hin, -⟩ := (h entry hmem value hread).field source index hsource
    exact hfield entry hmem index (hkey source hin hcell ▸ hsource)
  · obtain ⟨hin, -⟩ := (h entry hmem value hread).slot source slot hsource
    exact hslot entry hmem slot (hkey source hin hcell ▸ hsource)

/-- A variable that reads the reuse cell holds no token and is neither a scalar nor a constant:
when the frame holds the token of `.heap cell` in front and the counted object at `cell` has the
count 1, no token of `state` or of the rest of the frame is `.heap cell` (`Holds.sole_owner`), and
a scalar or a constant reads only uncounted objects (`VarHolds.noCounted`). -/
theorem Tracks.cell_reader {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State} {cell : Address}
    {object : HeapObject} (h : Tracks byteOrder state (.heap cell :: frame) cells logical counted)
    (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1) :
    ∀ entry ∈ state, logical.read entry.1 = some (.heap cell) →
      entry.2.kind.tokens = 0 ∧ entry.2.kind ≠ .scalar ∧ entry.2.kind ≠ .persistent := by
  intro ⟨x, var⟩ hmem hread
  dsimp only at hread ⊢
  have hperm : (tokensOf logical state ++ .heap cell :: frame).Perm
      (.heap cell :: (tokensOf logical state ++ frame)) := List.perm_middle
  obtain ⟨hroots, -, -⟩ := (h.covers.perm hperm).sole_owner hlookup hexclusive
  have hle := ownedAddressCount_varTokens_le logical cell (get?_of_mem h.nodup hmem)
  have hvar : varTokens logical x var = List.replicate var.kind.tokens (.heap cell) := by
    simp [varTokens, hread]
  rw [hvar, ownedAddressCount_replicate_heap] at hle
  simp only [↓reduceIte] at hle
  rw [ownedAddressCount_append] at hroots
  have huncounted : ¬ counted.Persistent (.heap cell) := fun hpersistent => by
    obtain ⟨object', hlookup', hreferences⟩ := hpersistent cell rfl
    rw [hlookup] at hlookup'
    cases hlookup'
    rw [hexclusive] at hreferences
    cases hreferences
  exact ⟨by omega, fun hkind => huncounted ((h.values _ hmem _ hread).noCounted (.inl hkind)),
    fun hkind => huncounted ((h.values _ hmem _ hread).noCounted (.inr hkind))⟩

/-- The premise `hstale` of `Tracks.reuse_moved` from the checker state, with no condition on
which variables read the cell: when the frame holds the token of `.heap cell` in front and the
counted object at `cell` has the count 1, it suffices that the variables of `kept` do not read
`.heap cell` (`hkept`), that every other record with no token that is neither a scalar nor a
constant has no constructor with fields (`hctor`), and that the origin of every field or slot
fact holds a token, is a scalar or a constant, or is in `kept` (`hfield`, `hslot`). These cover
every variable that reads the cell: it holds no token and is neither a scalar nor a constant
(`Tracks.cell_reader`). -/
theorem Tracks.not_cell {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State} {cell : Address}
    {object : HeapObject} {kept : FVarId → Prop}
    (h : Tracks byteOrder state (.heap cell :: frame) cells logical counted)
    (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hkept : ∀ x, kept x → logical.read x ≠ some (.heap cell))
    (hctor : ∀ entry ∈ state, entry.2.kind.tokens = 0 → entry.2.kind ≠ .scalar →
      entry.2.kind ≠ .persistent → ¬ kept entry.1 → ∀ info, entry.2.ctor? = some info →
        info.isRef = false)
    (hfield : ∀ entry ∈ state, ∀ source index, entry.2.field? = some (source, index) →
      ∀ entry' ∈ state, entry'.1 = source → entry'.2.kind.tokens = 0 →
        entry'.2.kind ≠ .scalar → entry'.2.kind ≠ .persistent → kept source)
    (hslot : ∀ entry ∈ state, ∀ source slot, entry.2.slot? = some (source, slot) →
      ∀ entry' ∈ state, entry'.1 = source → entry'.2.kind.tokens = 0 →
        entry'.2.kind ≠ .scalar → entry'.2.kind ≠ .persistent → kept source) :
    ∀ entry ∈ state, ∀ value, logical.read entry.1 = some value →
      (∀ info, entry.2.ctor? = some info → info.isRef = true → value ≠ .heap cell) ∧
      (∀ source index, entry.2.field? = some (source, index) →
        logical.read source ≠ some (.heap cell)) ∧
      (∀ source slot, entry.2.slot? = some (source, slot) →
        logical.read source ≠ some (.heap cell)) := by
  have hreader := h.cell_reader hlookup hexclusive
  intro entry hmem value hread
  refine ⟨fun info hinfo hrefInfo hvalue => ?_, fun source index hsource hcell => ?_,
    fun source slot hsource hcell => ?_⟩
  · subst hvalue
    obtain ⟨hzero, hscalar, hpersistent⟩ := hreader entry hmem hread
    by_cases hk : kept entry.1
    · exact hkept _ hk hread
    · rw [hctor entry hmem hzero hscalar hpersistent hk info hinfo] at hrefInfo
      cases hrefInfo
  · obtain ⟨hin, -⟩ := (h.values entry hmem value hread).field source index hsource
    obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hin
    obtain ⟨hzero, hscalar, hpersistent⟩ := hreader entry' hmem' hcell
    exact hkept _ (hfield entry hmem _ index hsource entry' hmem' rfl hzero hscalar hpersistent)
      hcell
  · obtain ⟨hin, -⟩ := (h.values entry hmem value hread).slot source slot hsource
    obtain ⟨entry', hmem', rfl⟩ := List.mem_map.mp hin
    obtain ⟨hzero, hscalar, hpersistent⟩ := hreader entry' hmem' hcell
    exact hkept _ (hslot entry hmem _ slot hsource entry' hmem' rfl hzero hscalar hpersistent)
      hcell

end CertiLean.Source.Ownership.Invariant
