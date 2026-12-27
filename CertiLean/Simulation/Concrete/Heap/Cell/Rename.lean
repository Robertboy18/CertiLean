/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Cell.Compact
public import CertiLean.Source.Ownership.RenameLaws

import all CertiLean.Runtime.Box

/-!
# Whole states renamed away from a cell

The compact state of a state without a cell (`State.compactCell`) is that state with its
addresses renamed by `compactAddress cell`, which is injective away from `cell`. A run from the
state without the cell has to give a run from the compact state that ends in the compact image of
its final state. This file has the relation such a run keeps, on whole heaps and all locals, and
its two ends, the state operations and steps that keep it, for every state, cell and renaming:

* `State.HeapRenamedOn rename dom left right`: `right` is `left` with its addresses renamed by
  `rename`, which is injective on `dom`; `dom` holds every address of a local or an object of
  `left` (`Value.SupportIn`, `HeapObject.SupportIn`) and every address from `left.next` on,
  `left` has no object outside `dom`, `right` none outside the image of `dom`, and the
  allocations correspond.
* `Value.supportIn_ne`, `HeapObject.supportIn_ne`: a value other than `.heap cell`, and an object
  none of whose synchronous children is `.heap cell`, have their addresses away from `cell`.
* `State.CellOut.heapRenamedOn_compactCell`: for a state at `CellOut` with no local at the cell,
  the compact state is the state without the cell renamed by `compactAddress cell` away from
  `cell`.
* `State.HeapRenamedOn.heapRenamed_skipAddress`: a state renamed by `compactAddress cell` away
  from `cell`, with `cell` below its `next`, is the image of the renamed state by
  `skipAddress cell` (`State.HeapRenamed`), the premise of `AllocationStateRelation.expandCell`.
* `State.HeapRenamedOn.read`, `write`, `allocate`, `allocate_fixed`, `insert`, `eraseObject`,
  `lookup`: reading and binding locals, allocating, storing and erasing objects keep the relation
  when the right state does the same at the renamed addresses with the renamed values.
* `HeapRenames`, `HeapRenames₁`, `Primitives.LetHeapRenaming`: the renaming laws of steps, for
  every renaming and `dom`: from related states the step from the right state with the renamed
  arguments reaches a related state with the renamed result.
* `LiteralEvaluation.heapRenames`, `BoxEvaluation.heapRenames`, `UnboxEvaluation.heapRenames`,
  `closurePartialApply.heapRenames`: the concrete literals, boxing, unboxing and partial
  applications keep the renaming, and with them every let primitive of `Source.Model.prims`
  other than calls (`Source.Model.prims_letHeapRenaming`).
* `EffectHeapRenames`, `Primitives.ReferenceEffectHeapRenaming`: the renaming laws of the
  reference effects `dec` and `del`.
* `SynchronousReleaseStep.heapRenamedOn`, `SynchronousRelease.heapRenamedOn`,
  `ConstructorReleaseField.heapRenamedOn`, `ConstructorReleaseFields.heapRenamedOn`,
  `referenceDecrement_heapRenames`, `deleteObject_heapRenames`: the release worklist, the release
  of constructor fields and the concrete `dec` and `del` keep the renaming, and with them the
  reference effects of `Source.Model.prims` (`Source.Model.prims_referenceEffectHeapRenaming`).
* `Increment.heapRenamedOn`, `DecrementNonfinal.heapRenamedOn`, `NatRep.heapRenamedOn`,
  `IntRep.heapRenamedOn`, `IntResult.heapRenamedOn`, `IntOp.Result.heapRenamedOn`,
  `NatModResult.heapRenamedOn`, `NatAbsKept.heapRenamedOn`: the count changes, the number
  representations and the results of the modeled externs keep the renaming, and with them every
  modeled extern (`Source.Model.Prim.heapRenames`), the calls of `Source.Model.prims`.
* `ConstructorAllocation.heapRenames`, `ObjectProjection.heapRenames`,
  `USizeProjection.heapRenames`, `ScalarProjection.heapRenames`, `IsShared.heapRenames`,
  `SetTag.heapRenamedOn`, `USizeSet.heapRenamedOn`, `ScalarSet.heapRenamedOn`,
  `ObjectSet.heapRenamedOn`, `State.HeapRenamedOn.caseTag?_eq`: the model's own steps keep the
  renaming, for every constructor, index, offset and type: allocation, the projections,
  `isShared`, the stores (through `State.HeapRenamedOn.change`) and the case tags.
* `CallHeapRenames`, `EvalArg.heapRenamedOn`, `EvalArgs.heapRenamedOn`, `EvalLet.heapRenamedOn`,
  `bindParams_heapRenamedOn`, `Exec.heapRenamedOn`: the arguments, every let value, the binding
  of parameters and every returning run keep the renaming, for every code, call relations with
  the renaming law between them and every primitives whose let primitives and reference effects
  keep it.
* `State.HeapRenamedOn.enter`, `State.HeapRenamedOn.leave`, `closedCall_heapRenames`: the frames
  of a call and the closed calls of every program keep the renaming, and with them the calls of
  `prims.closeCallsAt globals P` (`Source.Model.prims_closeCallsAt_heapRenames`).
* `Source.Model.prims_closeCallsAt_compactCall`: a call of `prims.closeCallsAt globals P` beside
  a cell at `CellOut` runs from the compact state, by the frame law and the renaming.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean (FVarId)

/-- `omega` over addresses: `Address` is unfolded to `Nat` first. -/
local macro "addr_omega" : tactic =>
  `(tactic| ((try simp only [Address] at *) <;> omega))

/-- `right` is `left` with its addresses renamed by `rename`, on the whole heap and all locals:
`rename` is injective on `dom`, which holds every address of a local or an object of `left` and
every address from `left.next` on; the object of `right` at `rename address` is the renamed
object of `left` at `address` for every `address` in `dom`, `left` has no object outside `dom`,
`right` has none outside the image of `dom`, and the allocations correspond. -/
structure State.HeapRenamedOn (rename : Address → Address) (dom : Address → Prop)
    (left right : State) : Prop where
  injective : ∀ a b, dom a → dom b → rename a = rename b → a = b
  fresh : ∀ k, dom (left.next + k)
  read_eq : ∀ fvarId, right.read fvarId = (left.read fvarId).map (Value.rename rename)
  read_support : ∀ fvarId value, left.read fvarId = some value → value.SupportIn dom
  heap_eq : ∀ address, dom address →
    right.heap (rename address) = (left.heap address).map (HeapObject.rename rename)
  heap_support : ∀ address object, left.heap address = some object → object.SupportIn dom
  absent : ∀ address, ¬ dom address → left.heap address = none
  outside : ∀ address, (∀ source, dom source → rename source ≠ address) →
    right.heap address = none
  next_eq : ∀ k, rename (left.next + k) = right.next + k

/-- A value other than `.heap cell` has its addresses away from `cell`. -/
theorem Value.supportIn_ne {cell : Address} {value : Value} (other : value ≠ .heap cell) :
    value.SupportIn (· ≠ cell) := by
  intro first second agree
  cases value with
  | heap address =>
      show Value.heap (first address) = Value.heap (second address)
      rw [agree address fun same => other (by rw [same])]
  | _ => rfl

/-- An object none of whose synchronous children is `.heap cell` has its addresses away from
`cell`. -/
theorem HeapObject.supportIn_ne {cell : Address} {object : HeapObject} {children : List Value}
    (childrenF : object.payload.synchronousChildren? = some children)
    (away : ∀ value ∈ children, value ≠ .heap cell) : object.SupportIn (· ≠ cell) := by
  intro first second agree
  have fixed :
      object.rename (fun address => if address = cell then cell + 1 else address) = object :=
    HeapObject.rename_eq_self childrenF fun value member =>
      Value.rename_eq_self fun address same => by
        have other : address ≠ cell := fun atCell => away value member (by rw [same, atCell])
        exact ite_eq_right_iff.2 fun atCell => absurd atCell other
  have agreeAway :
      (first ∘ fun address => if address = cell then cell + 1 else address) =
        (second ∘ fun address => if address = cell then cell + 1 else address) := by
    funext address
    show first (if address = cell then cell + 1 else address) =
      second (if address = cell then cell + 1 else address)
    split
    · exact agree _ (Nat.succ_ne_self cell)
    · rename_i other
      exact agree _ other
  rw [← fixed, HeapObject.rename_rename, HeapObject.rename_rename, agreeAway]

/-- **The compact state is renamed away from the cell.** For a state at `CellOut` whose locals do
not read `.heap cell`, the compact state is the state without the cell renamed by
`compactAddress cell` on the addresses other than `cell`, for every state, cell and object. -/
theorem State.CellOut.heapRenamedOn_compactCell {state : State} {cell : Address}
    {object : HeapObject} (out : state.CellOut cell object)
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell)) :
    State.HeapRenamedOn (compactAddress cell) (· ≠ cell) (state.eraseObject cell)
      ((state.eraseObject cell).compactCell cell) where
  injective a b aOther bOther same := by
    have images := congrArg (skipAddress cell) same
    rwa [skipAddress_compactAddress aOther, skipAddress_compactAddress bOther] at images
  fresh k := by
    have below := out.cell_lt
    show state.next + k ≠ cell
    addr_omega
  read_eq _ := rfl
  read_support fvarId value lookup :=
    Value.supportIn_ne fun same => locals fvarId (by rw [← same]; exact lookup)
  heap_eq address other := by
    show Option.map _ ((state.eraseObject cell).heap
        (skipAddress cell (compactAddress cell address))) = _
    rw [skipAddress_compactAddress other]
  heap_support address found lookup := by
    have other : address ≠ cell := by
      intro same
      rw [same, show (state.eraseObject cell).heap cell = none from Heap.erase_self _ _] at lookup
      cases lookup
    rw [State.eraseObject_heap_other other] at lookup
    obtain ⟨children, childrenF⟩ := out.synchronous address found other lookup
    exact HeapObject.supportIn_ne childrenF fun _ member =>
      out.child_ne other lookup childrenF member
  absent address notOther := by
    have same : address = cell := Decidable.of_not_not notOther
    subst same
    exact Heap.erase_self _ _
  outside address outsideA :=
    absurd (compactAddress_skipAddress cell address) (outsideA _ (skipAddress_ne cell address))
  next_eq k := by
    have below := out.cell_lt
    show compactAddress cell (state.next + k) = state.next - 1 + k
    unfold compactAddress
    split <;> addr_omega

/-- **Back to the image by `skipAddress`.** A state `right` renamed from `left` by
`compactAddress cell` away from `cell`, with `cell` below `left.next`, has `left` as its image by
`skipAddress cell`, for every pair of states and cell. -/
theorem State.HeapRenamedOn.heapRenamed_skipAddress {cell : Address} {left right : State}
    (renamed : State.HeapRenamedOn (compactAddress cell) (· ≠ cell) left right)
    (cellBelow : cell < left.next) :
    State.HeapRenamed (skipAddress cell) right left where
  injective := skipAddress_injective cell
  heap address := by
    have image := renamed.heap_eq (skipAddress cell address) (skipAddress_ne cell address)
    rw [compactAddress_skipAddress] at image
    rw [image]
    cases lookup : left.heap (skipAddress cell address) with
    | none => rfl
    | some found =>
        show some found = some ((found.rename (compactAddress cell)).rename (skipAddress cell))
        rw [HeapObject.rename_rename,
          renamed.heap_support _ _ lookup (skipAddress cell ∘ compactAddress cell) id
            fun _ other => skipAddress_compactAddress other,
          HeapObject.rename_id]
        rfl
  outside address outsideA := by
    by_cases same : address = cell
    · subst same
      exact renamed.absent _ fun other => other rfl
    · exact absurd (skipAddress_compactAddress same) (outsideA _)
  next k := by
    rw [← renamed.next_eq k]
    unfold skipAddress compactAddress
    split <;> split <;> addr_omega

/-! ### The state operations -/

/-- The image of the next address is the next address of the image. -/
theorem State.HeapRenamedOn.rename_next {rename : Address → Address} {dom : Address → Prop}
    {left right : State} (renamed : State.HeapRenamedOn rename dom left right) :
    rename left.next = right.next :=
  renamed.next_eq 0

/-- A renamed local reads the renamed value. -/
theorem State.HeapRenamedOn.read {rename : Address → Address} {dom : Address → Prop}
    {left right : State} (renamed : State.HeapRenamedOn rename dom left right)
    {fvarId : FVarId} {value : Value} (lookup : left.read fvarId = some value) :
    right.read fvarId = some (value.rename rename) := by
  rw [renamed.read_eq, lookup]
  rfl

/-- Binding a local to a value with its addresses in `dom` on the left and to the renamed value on
the right keeps the relation. -/
theorem State.HeapRenamedOn.write {rename : Address → Address} {dom : Address → Prop}
    {left right : State} (renamed : State.HeapRenamedOn rename dom left right) (fvarId : FVarId)
    {value : Value} (support : value.SupportIn dom) :
    State.HeapRenamedOn rename dom (left.write fvarId value)
      (right.write fvarId (value.rename rename)) where
  injective := renamed.injective
  fresh := renamed.fresh
  read_eq other := by
    rw [State.read_write, State.read_write]
    by_cases same : other.name = fvarId.name
    · rw [ite_eq_left same, ite_eq_left same]
      rfl
    · rw [ite_eq_right same, ite_eq_right same]
      exact renamed.read_eq other
  read_support other found lookup := by
    rw [State.read_write] at lookup
    by_cases same : other.name = fvarId.name
    · rw [ite_eq_left same] at lookup
      cases lookup
      exact support
    · rw [ite_eq_right same] at lookup
      exact renamed.read_support other found lookup
  heap_eq := renamed.heap_eq
  heap_support := renamed.heap_support
  absent := renamed.absent
  outside := renamed.outside
  next_eq := renamed.next_eq

/-- Allocating an object with its addresses in `dom` on the left and the renamed object on the
right keeps the relation, and the new value of the right is the renamed new value of the left. -/
theorem State.HeapRenamedOn.allocate {rename : Address → Address} {dom : Address → Prop}
    {left right : State} (renamed : State.HeapRenamedOn rename dom left right)
    {object : HeapObject} (support : object.SupportIn dom) :
    State.HeapRenamedOn rename dom (left.allocate object).1
        (right.allocate (object.rename rename)).1 ∧
      (right.allocate (object.rename rename)).2 = (left.allocate object).2.rename rename := by
  have nextImage := renamed.rename_next
  have nextIn : dom left.next := renamed.fresh 0
  have away : ∀ address, dom address → address ≠ left.next → rename address ≠ right.next :=
    fun address member other same =>
      other (renamed.injective _ _ member nextIn (same.trans nextImage.symm))
  refine ⟨⟨renamed.injective, fun k => ?_, renamed.read_eq, renamed.read_support, ?_, ?_, ?_, ?_,
    fun k => ?_⟩, ?_⟩
  · show dom (left.next + 1 + k)
    rw [Nat.add_assoc]
    exact renamed.fresh (1 + k)
  · intro address member
    show (right.heap.insert right.next (object.rename rename)) (rename address) =
      ((left.heap.insert left.next object) address).map (HeapObject.rename rename)
    by_cases same : address = left.next
    · rw [same, nextImage, Heap.insert_self, Heap.insert_self]
      rfl
    · rw [Heap.insert_other _ _ _ _ (away address member same), Heap.insert_other _ _ _ _ same]
      exact renamed.heap_eq address member
  · intro address found lookup
    change (left.heap.insert left.next object) address = some found at lookup
    by_cases same : address = left.next
    · rw [same, Heap.insert_self] at lookup
      cases lookup
      exact support
    · rw [Heap.insert_other _ _ _ _ same] at lookup
      exact renamed.heap_support address found lookup
  · intro address notIn
    show (left.heap.insert left.next object) address = none
    have other : address ≠ left.next := fun same => notIn (same ▸ nextIn)
    rw [Heap.insert_other _ _ _ _ other]
    exact renamed.absent address notIn
  · intro address outsideA
    show (right.heap.insert right.next (object.rename rename)) address = none
    have other : address ≠ right.next := fun same => outsideA _ nextIn (nextImage.trans same.symm)
    rw [Heap.insert_other _ _ _ _ other]
    exact renamed.outside address outsideA
  · show rename (left.next + 1 + k) = right.next + 1 + k
    rw [Nat.add_assoc, Nat.add_assoc]
    exact renamed.next_eq (1 + k)
  · show Value.heap right.next = Value.heap (rename left.next)
    rw [nextImage]

/-- Putting an object with its addresses in `dom` at an address of `dom` on the left, and the
renamed object at the renamed address on the right, keeps the relation. -/
theorem State.HeapRenamedOn.insert {rename : Address → Address} {dom : Address → Prop}
    {left right : State} (renamed : State.HeapRenamedOn rename dom left right)
    {address : Address} (member : dom address) {object : HeapObject}
    (support : object.SupportIn dom) :
    State.HeapRenamedOn rename dom { left with heap := left.heap.insert address object }
      { right with heap := right.heap.insert (rename address) (object.rename rename) } where
  injective := renamed.injective
  fresh := renamed.fresh
  read_eq := renamed.read_eq
  read_support := renamed.read_support
  heap_eq other otherIn := by
    show (right.heap.insert (rename address) (object.rename rename)) (rename other) =
      ((left.heap.insert address object) other).map (HeapObject.rename rename)
    by_cases same : other = address
    · rw [same, Heap.insert_self, Heap.insert_self]
      rfl
    · rw [Heap.insert_other _ _ _ _
          (fun images => same (renamed.injective _ _ otherIn member images)),
        Heap.insert_other _ _ _ _ same]
      exact renamed.heap_eq other otherIn
  heap_support other found lookup := by
    change (left.heap.insert address object) other = some found at lookup
    by_cases same : other = address
    · rw [same, Heap.insert_self] at lookup
      cases lookup
      exact support
    · rw [Heap.insert_other _ _ _ _ same] at lookup
      exact renamed.heap_support other found lookup
  absent other notIn := by
    show (left.heap.insert address object) other = none
    rw [Heap.insert_other _ _ _ _ fun same => notIn (by rw [same]; exact member)]
    exact renamed.absent other notIn
  outside other outsideA := by
    show (right.heap.insert (rename address) (object.rename rename)) other = none
    rw [Heap.insert_other _ _ _ _ fun same => outsideA _ member same.symm]
    exact renamed.outside other outsideA
  next_eq := renamed.next_eq

/-- Erasing the object at an address of `dom` on the left, and at the renamed address on the
right, keeps the relation. -/
theorem State.HeapRenamedOn.eraseObject {rename : Address → Address} {dom : Address → Prop}
    {left right : State} (renamed : State.HeapRenamedOn rename dom left right)
    {address : Address} (member : dom address) :
    State.HeapRenamedOn rename dom (left.eraseObject address)
      (right.eraseObject (rename address)) where
  injective := renamed.injective
  fresh := renamed.fresh
  read_eq := renamed.read_eq
  read_support := renamed.read_support
  heap_eq other otherIn := by
    show (right.heap.erase (rename address)) (rename other) =
      ((left.heap.erase address) other).map (HeapObject.rename rename)
    by_cases same : other = address
    · rw [same, Heap.erase_self, Heap.erase_self]
      rfl
    · rw [Heap.erase_other _ _ _
          (fun images => same (renamed.injective _ _ otherIn member images)),
        Heap.erase_other _ _ _ same]
      exact renamed.heap_eq other otherIn
  heap_support other found lookup := by
    change (left.heap.erase address) other = some found at lookup
    by_cases same : other = address
    · rw [same, Heap.erase_self] at lookup
      cases lookup
    · rw [Heap.erase_other _ _ _ same] at lookup
      exact renamed.heap_support other found lookup
  absent other notIn := by
    show (left.heap.erase address) other = none
    rw [Heap.erase_other _ _ _ fun same => notIn (by rw [same]; exact member)]
    exact renamed.absent other notIn
  outside other outsideA := by
    show (right.heap.erase (rename address)) other = none
    by_cases same : other = rename address
    · rw [same, Heap.erase_self]
    · rw [Heap.erase_other _ _ _ same]
      exact renamed.outside other outsideA
  next_eq := renamed.next_eq

/-- A renamed state holds the renamed object of an address in `dom`. -/
theorem State.HeapRenamedOn.lookup {rename : Address → Address} {dom : Address → Prop}
    {left right : State} (renamed : State.HeapRenamedOn rename dom left right)
    {address : Address} {object : HeapObject} (member : dom address)
    (found : left.heap address = some object) :
    right.heap (rename address) = some (object.rename rename) := by
  rw [renamed.heap_eq address member, found]
  rfl

/-- A step that allocates an object without addresses, from the right state, gives the related
state and the renamed value of the same allocation from the left state. -/
theorem State.HeapRenamedOn.allocate_fixed {rename : Address → Address} {dom : Address → Prop}
    {left right : State} (renamed : State.HeapRenamedOn rename dom left right)
    {object : HeapObject} (fixed : ∀ rename, object.rename rename = object)
    {step : State → State → Value → Prop}
    (stepRight : step right (right.allocate object).1 (right.allocate object).2) :
    ∃ right', step right right' ((left.allocate object).2.rename rename) ∧
      State.HeapRenamedOn rename dom (left.allocate object).1 right' ∧
      (left.allocate object).2.SupportIn dom := by
  have both := renamed.allocate (HeapObject.SupportIn.of_rename_eq (kept := dom) fixed)
  rw [fixed] at both
  exact ⟨_, both.2 ▸ stepRight, both.1, Value.supportIn_heap (renamed.fresh 0)⟩

/-! ### The renaming laws of the steps -/

/-- The renaming law of a step with arguments and a result: from states related by a renaming
on `dom` and arguments with their addresses in `dom`, the step from the right state with the
renamed arguments reaches a state related to the one of the left step, with the renamed result,
for every renaming and `dom`. -/
def HeapRenames (step : List Value → State → State → Value → Prop) : Prop :=
  ∀ ⦃rename : Address → Address⦄ ⦃dom : Address → Prop⦄ ⦃left right left' : State⦄
    ⦃values : List Value⦄ ⦃result : Value⦄,
    State.HeapRenamedOn rename dom left right → (∀ value ∈ values, value.SupportIn dom) →
    step values left left' result →
    ∃ right', step (values.map (Value.rename rename)) right right' (result.rename rename) ∧
      State.HeapRenamedOn rename dom left' right' ∧ result.SupportIn dom

/-- The renaming law of a step with one argument and a result. -/
def HeapRenames₁ (step : Value → State → State → Value → Prop) : Prop :=
  ∀ ⦃rename : Address → Address⦄ ⦃dom : Address → Prop⦄ ⦃left right left' : State⦄
    ⦃value result : Value⦄,
    State.HeapRenamedOn rename dom left right → value.SupportIn dom →
    step value left left' result →
    ∃ right', step (value.rename rename) right right' (result.rename rename) ∧
      State.HeapRenamedOn rename dom left' right' ∧ result.SupportIn dom

/-- The renaming laws of the let primitives other than calls. The closure of `applyClosure` and
the object of `reuse` come first in the list of arguments. -/
structure Primitives.LetHeapRenaming (primitives : Primitives) : Prop where
  literal : ∀ literal, HeapRenames fun _ => primitives.literal literal
  partialApply : ∀ name, HeapRenames (primitives.partialApply name)
  applyClosure : HeapRenames fun arguments => match arguments with
    | closure :: values => primitives.applyClosure closure values
    | [] => fun _ _ _ => False
  reset : ∀ fields, HeapRenames₁ (primitives.reset fields)
  reuse : ∀ info update, HeapRenames fun arguments => match arguments with
    | object :: values => primitives.reuse object info update values
    | [] => fun _ _ _ => False
  box : ∀ type, HeapRenames₁ (primitives.box type)
  unbox : ∀ type, HeapRenames₁ (primitives.unbox type)

/-- The concrete literal relation keeps the renaming: it allocates only objects without
addresses. -/
theorem LiteralEvaluation.heapRenames (limits : RuntimeLimits)
    (literal : Lean.Compiler.LCNF.LitValue) :
    HeapRenames fun _ => LiteralEvaluation limits literal := by
  intro rename dom left right left' values result renamed _ step
  cases step with
  | natImmediate small => exact ⟨right, .natImmediate small, renamed, fun _ _ _ => rfl⟩
  | natMPZ large => exact renamed.allocate_fixed (fun _ => rfl) (.natMPZ large)
  | string => exact renamed.allocate_fixed (fun _ => rfl) .string
  | uint8 | uint16 | uint32 | uint64 | usize =>
      exact ⟨right, by constructor, renamed, fun _ _ _ => rfl⟩

/-- The concrete boxing relation keeps the renaming: it allocates only objects without
addresses. -/
theorem BoxEvaluation.heapRenames (byteOrder : ByteOrder) (type : Lean.Expr) :
    HeapRenames₁ (BoxEvaluation byteOrder type) := by
  intro rename dom left right left' value result renamed _ step
  cases step
  case uint64 => exact renamed.allocate_fixed (fun _ => rfl) .uint64
  case usize => exact renamed.allocate_fixed (fun _ => rfl) .usize
  case float => exact renamed.allocate_fixed (fun _ => rfl) .float
  case float32 => exact renamed.allocate_fixed (fun _ => rfl) .float32
  all_goals exact ⟨right, by constructor, renamed, fun _ _ _ => rfl⟩

/-- The concrete unboxing relation keeps the renaming: it reads one object at an address in
`dom` and keeps the state. -/
theorem UnboxEvaluation.heapRenames (byteOrder : ByteOrder) (type : Lean.Expr) :
    HeapRenames₁ (UnboxEvaluation byteOrder type) := by
  intro rename dom left right left' value result renamed support step
  have payloadOf : ∀ object : HeapObject, (object.rename rename).payload =
      object.payload.rename rename := fun _ => rfl
  cases step with
  | uint64 found tag payload bytes =>
      exact ⟨right, .uint64 (renamed.lookup support.kept_of_heap found) tag
        (by rw [payloadOf, payload]; rfl) bytes, renamed, fun _ _ _ => rfl⟩
  | usize found tag payload =>
      exact ⟨right, .usize (renamed.lookup support.kept_of_heap found) tag
        (by rw [payloadOf, payload]; rfl), renamed, fun _ _ _ => rfl⟩
  | float found tag payload bytes =>
      exact ⟨right, .float (renamed.lookup support.kept_of_heap found) tag
        (by rw [payloadOf, payload]; rfl) bytes, renamed, fun _ _ _ => rfl⟩
  | float32 found tag payload bytes =>
      exact ⟨right, .float32 (renamed.lookup support.kept_of_heap found) tag
        (by rw [payloadOf, payload]; rfl) bytes, renamed, fun _ _ _ => rfl⟩
  | uint8 | uint16 | uint32 => exact ⟨right, by constructor, renamed, fun _ _ _ => rfl⟩

/-- A closure over arguments with their addresses in `dom` has its addresses in `dom`. -/
theorem HeapObject.supportIn_initialClosure {dom : Address → Prop} (function : Lean.Name)
    (arity : Nat) {fixedArgs : List Value} (support : ∀ value ∈ fixedArgs, value.SupportIn dom) :
    (HeapObject.initialClosure function arity fixedArgs).SupportIn dom :=
  fun first second agree => by
    show HeapObject.initialClosure function arity (fixedArgs.map (Value.rename first)) =
      HeapObject.initialClosure function arity (fixedArgs.map (Value.rename second))
    rw [List.map_congr_left fun value member => support value member first second agree]

/-- The concrete partial application keeps the renaming: it allocates the closure over its
arguments. -/
theorem closurePartialApply.heapRenames (globals : GlobalInfo) (function : Lean.Name) :
    HeapRenames (closurePartialApply globals function) := by
  intro rename dom left right left' fixedArgs result renamed support step
  obtain ⟨arity, known, short, objects, rfl, rfl⟩ := closurePartialApply_iff.mp step
  obtain ⟨renamed', image⟩ :=
    renamed.allocate (HeapObject.supportIn_initialClosure function arity support)
  refine ⟨_, closurePartialApply_iff.mpr ⟨arity, known, by rw [List.length_map]; exact short,
    (allObjectValues_map_rename rename fixedArgs).2 objects, rfl, image.symm⟩, renamed',
    Value.supportIn_heap (renamed.fresh 0)⟩

/-! ### The reference effects -/

/-- The renaming law of a step with one argument and no result: from related states and a value
with its addresses in `dom`, the step from the right state with the renamed value reaches a
state related to the one of the left step, for every renaming and `dom`. -/
def EffectHeapRenames (step : Value → State → State → Prop) : Prop :=
  ∀ ⦃rename : Address → Address⦄ ⦃dom : Address → Prop⦄ ⦃left right left' : State⦄
    ⦃value : Value⦄,
    State.HeapRenamedOn rename dom left right → value.SupportIn dom → step value left left' →
    ∃ right', step (value.rename rename) right right' ∧ State.HeapRenamedOn rename dom left' right'

/-- The renaming laws of the reference effects `dec` and `del`. -/
structure Primitives.ReferenceEffectHeapRenaming (primitives : Primitives) : Prop where
  decrement : ∀ count check persistent objects,
    EffectHeapRenames fun value => primitives.decrement value count check persistent objects
  delete : EffectHeapRenames primitives.delete

/-- The synchronous children of a renamed payload are its renamed children. -/
theorem Payload.synchronousChildren?_rename (rename : Address → Address) (payload : Payload) :
    (payload.rename rename).synchronousChildren? =
      payload.synchronousChildren?.map (List.map (Value.rename rename)) := by
  cases payload with
  | thunk value closure => cases value <;> cases closure <;> rfl
  | ref value => cases value <;> rfl
  | external cls =>
    by_cases plain : PlainClass cls <;> simp [Payload.rename, Payload.synchronousChildren?, plain]
  | _ => simp [Payload.rename, Payload.synchronousChildren?]

/-- The synchronous children of an object with its addresses in `dom` have theirs in `dom`. -/
theorem HeapObject.SupportIn.children {dom : Address → Prop} {object : HeapObject}
    {children : List Value} (support : object.SupportIn dom)
    (childrenF : object.payload.synchronousChildren? = some children) :
    ∀ value ∈ children, value.SupportIn dom := by
  intro value member first second agree
  have images := congrArg (fun object : HeapObject => object.payload.synchronousChildren?)
    (support first second agree)
  simp only [HeapObject.rename, Payload.synchronousChildren?_rename, childrenF, Option.map_some,
    Option.some.injEq] at images
  exact List.map_inj_left.mp images value member

/-- One step of the release worklist keeps the renaming: the right state takes the step of the
renamed worklist, for every worklist with its addresses in `dom`. -/
theorem SynchronousReleaseStep.heapRenamedOn {rename : Address → Address}
    {dom : Address → Prop} {worklist worklist' : List Value} {left left' right : State}
    (step : SynchronousReleaseStep worklist left worklist' left')
    (renamed : State.HeapRenamedOn rename dom left right)
    (support : ∀ value ∈ worklist, value.SupportIn dom) :
    ∃ right', SynchronousReleaseStep (worklist.map (Value.rename rename)) right
        (worklist'.map (Value.rename rename)) right' ∧
      State.HeapRenamedOn rename dom left' right' ∧ ∀ value ∈ worklist', value.SupportIn dom := by
  have tail : ∀ {first : Value} {rest : List Value}, (∀ value ∈ first :: rest,
      value.SupportIn dom) → ∀ value ∈ rest, value.SupportIn dom :=
    fun all value member => all value (List.mem_cons_of_mem _ member)
  cases step with
  | tagged => exact ⟨right, .tagged _ _ _, renamed, tail support⟩
  | uncounted found uncounted =>
      exact ⟨right, .uncounted (renamed.lookup (support _ List.mem_cons_self).kept_of_heap found)
        uncounted, renamed, tail support⟩
  | nonfinal found decrement =>
      have member := (support _ List.mem_cons_self).kept_of_heap
      exact ⟨_, .nonfinal (renamed.lookup member found) decrement,
        renamed.insert member ((renamed.heap_support _ _ found).withReferences _), tail support⟩
  | final found final childrenF =>
      have member := (support _ List.mem_cons_self).kept_of_heap
      refine ⟨_, ?_, renamed.eraseObject member, fun value inList => ?_⟩
      · rw [List.map_append]
        exact .final (renamed.lookup member found) final
          (by simp only [HeapObject.rename, Payload.synchronousChildren?_rename, childrenF,
            Option.map_some])
      · rcases List.mem_append.mp inList with inChildren | inRest
        · exact (renamed.heap_support _ _ found).children childrenF value inChildren
        · exact tail support value inRest

/-- The release worklist keeps the renaming, for every worklist with its addresses in `dom`. -/
theorem SynchronousRelease.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {worklist worklist' : List Value} {left left' : State}
    (release : SynchronousRelease worklist left worklist' left') :
    ∀ {right : State}, State.HeapRenamedOn rename dom left right →
      (∀ value ∈ worklist, value.SupportIn dom) →
      ∃ right', SynchronousRelease (worklist.map (Value.rename rename)) right
          (worklist'.map (Value.rename rename)) right' ∧
        State.HeapRenamedOn rename dom left' right' ∧ ∀ value ∈ worklist', value.SupportIn dom := by
  induction release with
  | refl => exact fun renamed support => ⟨_, .refl _ _, renamed, support⟩
  | tail step _ more =>
      intro _ renamed support
      obtain ⟨_, first, renamed', support'⟩ := step.heapRenamedOn renamed support
      obtain ⟨right', rest, renamed'', support''⟩ := more renamed' support'
      exact ⟨right', .tail first rest, renamed'', support''⟩

/-- Releasing one field of a constructor at an address of `dom` keeps the renaming, for every
constructor, index and state. -/
theorem ConstructorReleaseField.heapRenamedOn {rename : Address → Address}
    {dom : Address → Prop} {address index : Nat} {left left' right : State}
    (release : ConstructorReleaseField address index left left') (member : dom address)
    (renamed : State.HeapRenamedOn rename dom left right) :
    ∃ right', ConstructorReleaseField (rename address) index right right' ∧
      State.HeapRenamedOn rename dom left' right' := by
  cases release with
  | intro found payload field release foundReleased payloadReleased fieldReleased =>
      have child := (renamed.heap_support _ _ found).field payload field
      obtain ⟨_, release', renamed', -⟩ := release.heapRenamedOn renamed fun value inList => by
        rw [List.mem_singleton.mp inList]
        exact child
      have stored := renamed'.insert member
        ((renamed'.heap_support _ _ foundReleased).withObjectField index
          (Value.SupportIn.erased dom))
      rw [HeapObject.withObjectField_rename] at stored
      exact ⟨_, .intro (renamed.lookup member found) (congrArg (Payload.rename rename) payload)
        (by simp [List.getElem?_map, field]) release' (renamed'.lookup member foundReleased)
        (congrArg (Payload.rename rename) payloadReleased)
        (by simp [List.getElem?_map, fieldReleased]), stored⟩

/-- Releasing a prefix of the fields of a constructor at an address of `dom` keeps the renaming,
for every constructor, prefix and state. -/
theorem ConstructorReleaseFields.heapRenamedOn {rename : Address → Address}
    {dom : Address → Prop} {address start count : Nat} {left left' : State}
    (release : ConstructorReleaseFields address start count left left') :
    dom address → ∀ {right : State}, State.HeapRenamedOn rename dom left right →
      ∃ right', ConstructorReleaseFields (rename address) start count right right' ∧
        State.HeapRenamedOn rename dom left' right' := by
  induction release with
  | zero => exact fun _ _ renamed => ⟨_, .zero _ _ _, renamed⟩
  | succ field _ more =>
      intro member _ renamed
      obtain ⟨_, field', renamed'⟩ := field.heapRenamedOn member renamed
      obtain ⟨right', rest, renamed''⟩ := more member renamed'
      exact ⟨right', .succ field' rest, renamed''⟩

/-- The concrete `dec` keeps the renaming, for every count and flags: the release worklist and
the release of the fields of a known constructor read and free objects of `dom` only. -/
theorem referenceDecrement_heapRenames (count : Nat) (check persistent : Bool)
    (objects : Option Nat) :
    EffectHeapRenames fun value => ReferenceDecrement value count check persistent objects := by
  intro rename dom left right left' value renamed support run
  have one : ∀ entry ∈ [value], entry.SupportIn dom := fun entry inList => by
    rw [List.mem_singleton.mp inList]
    exact support
  cases run with
  | persistent => exact ⟨right, .persistent _ _ _ _ _, renamed⟩
  | taggedChecked _ _ single => exact ⟨right, .taggedChecked _ _ single _, renamed⟩
  | genericHeap single release =>
      obtain ⟨right', release', renamed', -⟩ := release.heapRenamedOn renamed one
      exact ⟨right', .genericHeap single release', renamed'⟩
  | knownShared single found shared release =>
      obtain ⟨right', release', renamed', -⟩ := release.heapRenamedOn renamed one
      exact ⟨right', .knownShared single (renamed.lookup support.kept_of_heap found) shared
        release', renamed'⟩
  | knownExclusive single found payload references fewer release =>
      have member := support.kept_of_heap
      obtain ⟨_, release', renamed'⟩ := release.heapRenamedOn member renamed
      exact ⟨_, .knownExclusive single (renamed.lookup member found)
        (congrArg (Payload.rename rename) payload) references
        (by rw [List.length_map]; exact fewer) release', renamed'.eraseObject member⟩

/-- The concrete `del` keeps the renaming: it frees an object of `dom`. -/
theorem deleteObject_heapRenames : EffectHeapRenames DeleteObject := by
  intro rename dom left right left' value renamed support run
  cases run with
  | tagged => exact ⟨right, .tagged _ _, renamed⟩
  | scalar => exact ⟨right, .scalar _ _, renamed⟩
  | heap found =>
      have member := support.kept_of_heap
      exact ⟨_, .heap (renamed.lookup member found), renamed.eraseObject member⟩

/-- The renaming laws of `dec` and `del` hold at every primitives whose `dec` and `del` are the
concrete `ReferenceDecrement` and `DeleteObject`. -/
theorem Primitives.ReferenceEffectHeapRenaming.of_concrete {primitives : Primitives}
    (decrement : primitives.decrement = ReferenceDecrement)
    (delete : primitives.delete = DeleteObject) : primitives.ReferenceEffectHeapRenaming := by
  refine ⟨fun count check persistent objects => ?_, ?_⟩
  · rw [decrement]
    exact referenceDecrement_heapRenames count check persistent objects
  · rw [delete]
    exact deleteObject_heapRenames

/-- An increment keeps the renaming: it changes the counts of one object of `dom`. -/
theorem Increment.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {left right left' : State} {value : Value} {count : Nat} {check persistent : Bool}
    (renamed : State.HeapRenamedOn rename dom left right) (support : value.SupportIn dom)
    (step : Increment value count check persistent left left') :
    ∃ right', Increment (value.rename rename) count check persistent right right' ∧
      State.HeapRenamedOn rename dom left' right' := by
  cases step with
  | persistent => exact ⟨right, .persistent _ _ _ _, renamed⟩
  | taggedChecked => exact ⟨right, .taggedChecked _ _ _, renamed⟩
  | heap found =>
      have member := support.kept_of_heap
      exact ⟨_, .heap (renamed.lookup member found),
        renamed.insert member ((renamed.heap_support _ _ found).withReferences _)⟩

/-- A non-final decrement keeps the renaming: it changes the counts of one object of `dom`. -/
theorem DecrementNonfinal.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {left right left' : State} {value : Value} {check persistent : Bool}
    {objects : Option Nat} (renamed : State.HeapRenamedOn rename dom left right)
    (support : value.SupportIn dom)
    (step : DecrementNonfinal value check persistent objects left left') :
    ∃ right', DecrementNonfinal (value.rename rename) check persistent objects right right' ∧
      State.HeapRenamedOn rename dom left' right' := by
  cases step with
  | persistent => exact ⟨right, .persistent _ _ _ _, renamed⟩
  | taggedChecked => exact ⟨right, .taggedChecked _ _ _, renamed⟩
  | heap found decrement =>
      have member := support.kept_of_heap
      exact ⟨_, .heap (renamed.lookup member found) decrement,
        renamed.insert member ((renamed.heap_support _ _ found).withReferences _)⟩

/-! ### The model's own steps -/

/-- Changing an object of `dom` by a change that commutes with every renaming, on the left at its
address and on the right at the renamed address, keeps the relation. -/
theorem State.HeapRenamedOn.change {rename : Address → Address} {dom : Address → Prop}
    {left right : State} (renamed : State.HeapRenamedOn rename dom left right)
    {address : Address} {object : HeapObject} (member : dom address)
    (found : left.heap address = some object) (change : HeapObject → HeapObject)
    (commutes : ∀ (first : Address → Address) (object : HeapObject),
      (change object).rename first = change (object.rename first)) :
    State.HeapRenamedOn rename dom (left.replaceObject address (change object))
      (right.replaceObject (rename address) (change (object.rename rename))) := by
  have changed := renamed.insert member (object := change object) fun first second agree => by
    rw [commutes, commutes, renamed.heap_support _ _ found first second agree]
  rw [commutes] at changed
  exact changed

/-- A value with its addresses in `dom` has the case tag of its renaming in the renamed state: the
renamed object keeps its header. -/
theorem State.HeapRenamedOn.caseTag?_eq {rename : Address → Address} {dom : Address → Prop}
    {left right : State} (renamed : State.HeapRenamedOn rename dom left right) {value : Value}
    (support : value.SupportIn dom) :
    (value.rename rename).caseTag? right = value.caseTag? left := by
  cases value with
  | heap address =>
      show (right.heap (rename address)).map _ = (left.heap address).map _
      rw [renamed.heap_eq address support.kept_of_heap]
      cases left.heap address <;> rfl
  | _ => rfl

open CertiLean.Source.Model in
/-- Renaming preserves both successful constructor-tag reads and rejected payloads. -/
theorem State.HeapRenamedOn.objectTag?_eq {rename : Address → Address} {dom : Address → Prop}
    {left right : State} (renamed : State.HeapRenamedOn rename dom left right) {value : Value}
    (support : value.SupportIn dom) :
    objectTag? right (value.rename rename) = objectTag? left value := by
  cases value with
  | scalar _ | tagged _ => rfl
  | heap address =>
    change objectTag? right (.heap (rename address)) = _
    simp only [objectTag?, renamed.heap_eq address support.kept_of_heap]
    cases left.heap address with
    | none => rfl
    | some object =>
      cases payload : object.payload <;> simp [HeapObject.rename, Payload.rename, payload]

/-- Constructor allocation keeps the renaming, for every constructor: a scalar constructor gives
a tagged value, every other one allocates the initial object of its fields. -/
theorem ConstructorAllocation.heapRenames (info : Lean.Compiler.LCNF.CtorInfo) :
    HeapRenames (ConstructorAllocation info) := by
  intro rename dom left right left' fields result renamed support run
  unfold ConstructorAllocation at run ⊢
  by_cases scalar : info.isScalar
  · rw [ite_eq_left scalar] at run
    obtain ⟨rfl, rfl⟩ := run
    refine ⟨right, ?_, renamed, fun _ _ _ => rfl⟩
    rw [ite_eq_left scalar]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right scalar] at run
    have after : (left.allocate (HeapObject.initialConstructor info fields)).1 = left' :=
      congrArg Prod.fst run
    have value : (left.allocate (HeapObject.initialConstructor info fields)).2 = result :=
      congrArg Prod.snd run
    subst after value
    obtain ⟨renamed', image⟩ :=
      renamed.allocate (HeapObject.SupportIn.initialConstructor info support)
    refine ⟨_, ?_, renamed', Value.supportIn_heap (renamed.fresh 0)⟩
    rw [ite_eq_right scalar]
    exact Prod.ext rfl image

/-- Object projection keeps the renaming, for every index: it reads the renamed field of the
renamed object, and the field has its addresses in `dom`. -/
theorem ObjectProjection.heapRenames (index : Nat) : HeapRenames₁ (ObjectProjection index) := by
  intro rename dom left right left' value result renamed support run
  cases run with
  | constructor found payload field =>
      refine ⟨right, .constructor (renamed.lookup support.kept_of_heap found)
        (congrArg (Payload.rename rename) payload) ?_, renamed,
        (renamed.heap_support _ _ found).field payload field⟩
      simp [field]

/-- Machine-word projection keeps the renaming, for every index: it reads the same word. -/
theorem USizeProjection.heapRenames (index : Nat) : HeapRenames₁ (USizeProjection index) := by
  intro rename dom left right left' value result renamed support run
  cases run with
  | constructor found payload base field =>
      exact ⟨right, .constructor (renamed.lookup support.kept_of_heap found)
        (congrArg (Payload.rename rename) payload) (by simpa using base) (by simpa using field),
        renamed, fun _ _ _ => rfl⟩

/-- Scalar projection keeps the renaming, for every byte order, word index, offset and type: it
reads the same bytes. -/
theorem ScalarProjection.heapRenames (byteOrder : ByteOrder) (wordIndex offset : Nat)
    (resultType : Lean.Expr) :
    HeapRenames₁ (ScalarProjection byteOrder wordIndex offset resultType) := by
  intro rename dom left right left' value result renamed support run
  cases run with
  | constructor found payload wordAt typed stored bound slice =>
      exact ⟨right, .constructor (renamed.lookup support.kept_of_heap found)
        (congrArg (Payload.rename rename) payload) (by simpa using wordAt) typed stored bound
        slice, renamed, fun _ _ _ => rfl⟩

/-- `isShared` keeps the renaming: the renamed object has the same header. -/
theorem IsShared.heapRenames : HeapRenames₁ IsShared := by
  intro rename dom left right left' value result renamed support run
  cases run with
  | heap found =>
      have shared := IsShared.heap (renamed.lookup support.kept_of_heap found)
      exact ⟨right, shared, renamed, fun _ _ _ => rfl⟩

/-- A tag change keeps the renaming: the renamed object of `dom` changes its tag. -/
theorem SetTag.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {left right left' : State} {target : Value} {tag : Nat}
    (renamed : State.HeapRenamedOn rename dom left right) (support : target.SupportIn dom)
    (step : SetTag target tag left left') :
    ∃ right', SetTag (target.rename rename) tag right right' ∧
      State.HeapRenamedOn rename dom left' right' := by
  cases step with
  | constructor found payload =>
      have member := support.kept_of_heap
      exact ⟨_, .constructor (renamed.lookup member found)
          (congrArg (Payload.rename rename) payload),
        renamed.change member found (·.withTag tag) fun _ _ => rfl⟩

/-- A machine-word store keeps the renaming: the renamed object of `dom` stores the same word. -/
theorem USizeSet.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {left right left' : State} {target value : Value} {index : Nat}
    (renamed : State.HeapRenamedOn rename dom left right) (support : target.SupportIn dom)
    (step : USizeSet target index value left left') :
    ∃ right', USizeSet (target.rename rename) index (value.rename rename) right right' ∧
      State.HeapRenamedOn rename dom left' right' := by
  cases step with
  | constructor found payload base inRange =>
      rename_i object address word fields words bytes
      have member := support.kept_of_heap
      have stored := USizeSet.constructor (index := index) (value := word)
        (renamed.lookup member found) (congrArg (Payload.rename rename) payload)
        (by simpa using base) (by simpa using inRange)
      rw [List.length_map] at stored
      exact ⟨_, stored, renamed.change member found (·.withUSizeField (index - fields.length) word)
        fun first object => HeapObject.withUSizeField_rename first object _ _⟩

/-- A scalar store keeps the renaming: the renamed object of `dom` stores the same bytes. -/
theorem ScalarSet.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {left right left' : State} {byteOrder : ByteOrder} {target value : Value}
    {wordIndex offset : Nat} {type : Lean.Expr}
    (renamed : State.HeapRenamedOn rename dom left right) (support : target.SupportIn dom)
    (step : ScalarSet byteOrder target wordIndex offset value type left left') :
    ∃ right', ScalarSet byteOrder (target.rename rename) wordIndex offset (value.rename rename)
        type right right' ∧ State.HeapRenamedOn rename dom left' right' := by
  cases step with
  | constructor found payload wordAt typed encoded bound =>
      rename_i object bytes address scalar fields words scalarBytes
      have member := support.kept_of_heap
      exact ⟨_, .constructor (renamed.lookup member found)
          (congrArg (Payload.rename rename) payload) (by simpa using wordAt) typed encoded bound,
        renamed.change member found (·.withScalarBytes offset bytes)
          fun first object => HeapObject.withScalarBytes_rename first object _ _⟩

/-- An object-field store keeps the renaming: the renamed object of `dom` stores the renamed
value, which has its addresses in `dom`. -/
theorem ObjectSet.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {left right left' : State} {target value : Value} {index : Nat}
    (renamed : State.HeapRenamedOn rename dom left right) (support : target.SupportIn dom)
    (stored : value.SupportIn dom) (step : ObjectSet target index value left left') :
    ∃ right', ObjectSet (target.rename rename) index (value.rename rename) right right' ∧
      State.HeapRenamedOn rename dom left' right' := by
  cases step with
  | constructor found payload inRange isObject =>
      have member := support.kept_of_heap
      have changed := renamed.insert member
        ((renamed.heap_support _ _ found).withObjectField index stored)
      rw [HeapObject.withObjectField_rename] at changed
      exact ⟨_, .constructor (renamed.lookup member found)
        (congrArg (Payload.rename rename) payload) (by simpa using inRange)
        (isObject.rename rename), changed⟩

/-! ### The let values and the runs -/

/-- Evaluating one argument keeps the renaming, for every call relations: it evaluates to the
renamed value from the renamed state, and the value has its addresses in `dom`. -/
theorem EvalArg.heapRenamedOn {primitives : Primitives}
    {call call' : Lean.Name → List Value → State → State → Value → Prop}
    {rename : Address → Address} {dom : Address → Prop} {left right : State}
    {arg : Lean.Compiler.LCNF.Arg .impure} {value : (Source.withCall (model primitives) call).Value}
    (renamed : State.HeapRenamedOn rename dom left right)
    (run : EvalArg (Source.withCall (model primitives) call) left arg value) :
    EvalArg (Source.withCall (model primitives) call') right arg (Value.rename rename value) ∧
      Value.SupportIn dom value := by
  cases run with
  | erased => exact ⟨.erased, fun _ _ _ => rfl⟩
  | fvar read => exact ⟨.fvar (renamed.read read), renamed.read_support _ _ read⟩

/-- Argument evaluation keeps the renaming, for every call relations: the arguments evaluate to
the renamed values from the renamed state, and every value has its addresses in `dom`. -/
theorem EvalArgs.heapRenamedOn {primitives : Primitives}
    {call call' : Lean.Name → List Value → State → State → Value → Prop}
    {rename : Address → Address} {dom : Address → Prop} {left right : State}
    {args : List (Lean.Compiler.LCNF.Arg .impure)}
    {values : List (Source.withCall (model primitives) call).Value}
    (renamed : State.HeapRenamedOn rename dom left right)
    (run : EvalArgs (Source.withCall (model primitives) call) left args values) :
    EvalArgs (Source.withCall (model primitives) call') right args
        (values.map (Value.rename rename)) ∧ ∀ value ∈ values, Value.SupportIn dom value := by
  induction run with
  | nil => exact ⟨.nil, fun _ member => nomatch member⟩
  | cons arg _ ih =>
      obtain ⟨rest, support⟩ := ih
      obtain ⟨first, kept⟩ := EvalArg.heapRenamedOn (call' := call') renamed arg
      refine ⟨.cons first rest, ?_⟩
      intro value member
      rcases List.mem_cons.mp member with rfl | member
      · exact kept
      · exact support value member

/-- The renaming law from the calls of `call` to those of `call'`: every call of `call` has a
call of `call'` from the renamed state on the renamed arguments with the renamed result, for every
callee, renaming and `dom`. `∀ callee, HeapRenames (call callee)` is the law from `call` to
itself. -/
def CallHeapRenames (call call' : Lean.Name → List Value → State → State → Value → Prop) : Prop :=
  ∀ (callee : Lean.Name) ⦃rename : Address → Address⦄ ⦃dom : Address → Prop⦄
    ⦃left right left' : State⦄ ⦃values : List Value⦄ ⦃result : Value⦄,
    State.HeapRenamedOn rename dom left right → (∀ value ∈ values, value.SupportIn dom) →
    call callee values left left' result →
    ∃ right', call' callee (values.map (Value.rename rename)) right right'
        (result.rename rename) ∧
      State.HeapRenamedOn rename dom left' right' ∧ result.SupportIn dom

/-- The let step keeps the renaming, for every call relations with the renaming law from the
first to the second and every primitives whose let primitives keep it: it gives the renamed
result from the renamed state, the states after it are related, and the result has its addresses
in `dom`. -/
theorem EvalLet.heapRenamedOn {primitives : Primitives}
    {call call' : Lean.Name → List Value → State → State → Value → Prop}
    (lets : primitives.LetHeapRenaming) (calls : CallHeapRenames call call')
    {rename : Address → Address} {dom : Address → Prop}
    {left left' : (Source.withCall (model primitives) call).State} {right : State}
    {type : Lean.Expr} {value : Lean.Compiler.LCNF.LetValue .impure}
    {result : (Source.withCall (model primitives) call).Value}
    (renamed : State.HeapRenamedOn rename dom left right)
    (run : EvalLet (Source.withCall (model primitives) call) left type value left' result) :
    ∃ right' : State, EvalLet (Source.withCall (model primitives) call') right type value right'
        (Value.rename rename result) ∧ State.HeapRenamedOn rename dom left' right' ∧
      Value.SupportIn dom result := by
  have both : ∀ {fvarId : FVarId} {first : Value} {rest : List Value},
      State.read left fvarId = some first → (∀ value ∈ rest, value.SupportIn dom) →
      ∀ value ∈ first :: rest, value.SupportIn dom := by
    intro _ _ _ read support value member
    rcases List.mem_cons.mp member with rfl | member
    · exact renamed.read_support _ _ read
    · exact support value member
  cases run with
  | literal step =>
      obtain ⟨right', step', rest⟩ := lets.literal _ renamed (values := []) nofun step
      exact ⟨right', .literal step', rest⟩
  | erased => exact ⟨right, .erased, renamed, fun _ _ _ => rfl⟩
  | closureApply read argsRun step =>
      obtain ⟨args', support⟩ := EvalArgs.heapRenamedOn (call' := call') renamed argsRun
      obtain ⟨right', step', rest⟩ :=
        lets.applyClosure (values := _ :: _) renamed (both read support) step
      exact ⟨right', .closureApply (renamed.read read) args' step', rest⟩
  | constructor argsRun step =>
      obtain ⟨args', support⟩ := EvalArgs.heapRenamedOn (call' := call') renamed argsRun
      obtain ⟨right', step', rest⟩ := ConstructorAllocation.heapRenames _ renamed support step
      exact ⟨right', .constructor args' step', rest⟩
  | objectProjection read step =>
      obtain ⟨right', step', rest⟩ :=
        ObjectProjection.heapRenames _ renamed (renamed.read_support _ _ read) step
      exact ⟨right', .objectProjection (renamed.read read) step', rest⟩
  | usizeProjection read step =>
      obtain ⟨right', step', rest⟩ :=
        USizeProjection.heapRenames _ renamed (renamed.read_support _ _ read) step
      exact ⟨right', .usizeProjection (renamed.read read) step', rest⟩
  | scalarProjection read step =>
      obtain ⟨right', step', rest⟩ :=
        ScalarProjection.heapRenames _ _ _ _ renamed (renamed.read_support _ _ read) step
      exact ⟨right', .scalarProjection (renamed.read read) step', rest⟩
  | fullApply argsRun step =>
      obtain ⟨args', support⟩ := EvalArgs.heapRenamedOn (call' := call') renamed argsRun
      obtain ⟨right', step', rest⟩ := calls _ renamed support step
      exact ⟨right', .fullApply args' step', rest⟩
  | partialApply argsRun step =>
      obtain ⟨args', support⟩ := EvalArgs.heapRenamedOn (call' := call') renamed argsRun
      obtain ⟨right', step', rest⟩ := lets.partialApply _ renamed support step
      exact ⟨right', .partialApply args' step', rest⟩
  | reset read step =>
      obtain ⟨right', step', rest⟩ :=
        lets.reset _ renamed (renamed.read_support _ _ read) step
      exact ⟨right', .reset (renamed.read read) step', rest⟩
  | reuse read argsRun step =>
      obtain ⟨args', support⟩ := EvalArgs.heapRenamedOn (call' := call') renamed argsRun
      obtain ⟨right', step', rest⟩ :=
        lets.reuse _ _ (values := _ :: _) renamed (both read support) step
      exact ⟨right', .reuse (renamed.read read) args' step', rest⟩
  | box read step =>
      obtain ⟨right', step', rest⟩ := lets.box _ renamed (renamed.read_support _ _ read) step
      exact ⟨right', .box (renamed.read read) step', rest⟩
  | unbox read step =>
      obtain ⟨right', step', rest⟩ := lets.unbox _ renamed (renamed.read_support _ _ read) step
      exact ⟨right', .unbox (renamed.read read) step', rest⟩
  | isShared read step =>
      obtain ⟨right', step', rest⟩ :=
        IsShared.heapRenames renamed (renamed.read_support _ _ read) step
      exact ⟨right', .isShared (renamed.read read) step', rest⟩

/-- Binding parameters keeps the renaming, for every call relations, parameters and values with
their addresses in `dom`: the renamed values bind from the renamed state. -/
theorem bindParams_heapRenamedOn {primitives : Primitives}
    {call call' : Lean.Name → List Value → State → State → Value → Prop}
    {rename : Address → Address} {dom : Address → Prop} :
    ∀ (params : List (Lean.Compiler.LCNF.Param .impure))
      (values : List (Source.withCall (model primitives) call).Value)
      (left left' : (Source.withCall (model primitives) call).State) (right : State),
      State.HeapRenamedOn rename dom left right → (∀ value ∈ values, Value.SupportIn dom value) →
      bindParams (Source.withCall (model primitives) call) params values left = some left' →
      ∃ right' : State, bindParams (Source.withCall (model primitives) call') params
          (values.map (Value.rename rename)) right = some right' ∧
        State.HeapRenamedOn rename dom left' right'
  | [], [], left, left', right, renamed, _, bound => by
      simp only [bindParams, Option.some.injEq] at bound
      subst bound
      exact ⟨right, rfl, renamed⟩
  | param :: params, value :: values, left, left', right, renamed, support, bound => by
      simp only [bindParams] at bound
      exact bindParams_heapRenamedOn params values _ left' _
        (renamed.write param.fvarId (support value (List.mem_cons.mpr (Or.inl rfl))))
        (fun other member => support other (List.mem_cons.mpr (Or.inr member))) bound
  | [], _ :: _, _, _, _, _, _, bound => by simp [bindParams] at bound
  | _ :: _, [], _, _, _, _, _, bound => by simp [bindParams] at bound

/-- **The returning runs keep the renaming**, for every code, join points, call relations with
the renaming law from the first to the second and primitives whose let primitives and reference
effects keep it: the run from the renamed state returns the renamed result, the final states are
related, and the result has its addresses in `dom`. -/
theorem Exec.heapRenamedOn {primitives : Primitives}
    {call call' : Lean.Name → List Value → State → State → Value → Prop}
    (lets : primitives.LetHeapRenaming) (refs : primitives.ReferenceEffectHeapRenaming)
    (calls : CallHeapRenames call call') {rename : Address → Address}
    {dom : Address → Prop} {joins : JoinEnv}
    {left : (Source.withCall (model primitives) call).State}
    {code : Lean.Compiler.LCNF.Code .impure}
    {outcome : ExecResult (Source.withCall (model primitives) call)}
    (run : Exec (Source.withCall (model primitives) call) joins left code outcome) :
    ∀ {result : (Source.withCall (model primitives) call).Value}
      {final : (Source.withCall (model primitives) call).State},
      outcome = .returned result final → ∀ {right : State},
      State.HeapRenamedOn rename dom left right →
      ∃ right' : State, Exec (Source.withCall (model primitives) call') joins right code
          (.returned (Value.rename rename result) right') ∧
        State.HeapRenamedOn rename dom final right' ∧ Value.SupportIn dom result := by
  induction run with
  | letStep hvalue hnext ih =>
      intro result final same right renamed
      obtain ⟨right', step', renamed', kept⟩ := EvalLet.heapRenamedOn lets calls renamed hvalue
      obtain ⟨right'', run', rest⟩ := ih same (renamed'.write _ kept)
      exact ⟨right'', .letStep step' run', rest⟩
  | joinPoint hnext ih =>
      intro result final same right renamed
      obtain ⟨right', run', rest⟩ := ih same renamed
      exact ⟨right', .joinPoint run', rest⟩
  | jump hjoin hargs hbind hbody ih =>
      intro result final same right renamed
      obtain ⟨args', support⟩ := EvalArgs.heapRenamedOn (call' := call') renamed hargs
      obtain ⟨right', bind', renamed'⟩ :=
        bindParams_heapRenamedOn (call' := call') _ _ _ _ _ renamed support hbind
      obtain ⟨right'', run', rest⟩ := ih same renamed'
      exact ⟨right'', .jump hjoin args' bind' run', rest⟩
  | cases hdiscr htag hselect hbody ih =>
      intro result final same right renamed
      obtain ⟨right', run', rest⟩ := ih same renamed
      exact ⟨right', .cases (renamed.read hdiscr)
        ((Value.readTag?_congr (renamed.caseTag?_eq (renamed.read_support _ _ hdiscr)) _).trans
          htag) hselect run', rest⟩
  | «return» hvalue =>
      intro result final same right renamed
      cases same
      exact ⟨right, .return (renamed.read hvalue), renamed, renamed.read_support _ _ hvalue⟩
  | unreachable =>
      intro result final same
      cases same
  | objectSet hobject hvalue hset hnext ih =>
      intro result final same right renamed
      obtain ⟨arg', stored⟩ := EvalArg.heapRenamedOn (call' := call') renamed hvalue
      obtain ⟨right', set', renamed'⟩ :=
        ObjectSet.heapRenamedOn renamed (renamed.read_support _ _ hobject) stored hset
      obtain ⟨right'', run', rest⟩ := ih same renamed'
      exact ⟨right'', .objectSet (renamed.read hobject) arg' set' run', rest⟩
  | usizeSet hobject hvalue hset hnext ih =>
      intro result final same right renamed
      obtain ⟨right', set', renamed'⟩ :=
        USizeSet.heapRenamedOn renamed (renamed.read_support _ _ hobject) hset
      obtain ⟨right'', run', rest⟩ := ih same renamed'
      exact ⟨right'', .usizeSet (renamed.read hobject) (renamed.read hvalue) set' run', rest⟩
  | scalarSet hobject hvalue hset hnext ih =>
      intro result final same right renamed
      obtain ⟨right', set', renamed'⟩ :=
        ScalarSet.heapRenamedOn renamed (renamed.read_support _ _ hobject) hset
      obtain ⟨right'', run', rest⟩ := ih same renamed'
      exact ⟨right'', .scalarSet (renamed.read hobject) (renamed.read hvalue) set' run', rest⟩
  | setTag hobject hset hnext ih =>
      intro result final same right renamed
      obtain ⟨right', set', renamed'⟩ :=
        SetTag.heapRenamedOn renamed (renamed.read_support _ _ hobject) hset
      obtain ⟨right'', run', rest⟩ := ih same renamed'
      exact ⟨right'', .setTag (renamed.read hobject) set' run', rest⟩
  | increment hvalue hinc hnext ih =>
      intro result final same right renamed
      obtain ⟨right', inc', renamed'⟩ :=
        Increment.heapRenamedOn renamed (renamed.read_support _ _ hvalue) hinc
      obtain ⟨right'', run', rest⟩ := ih same renamed'
      exact ⟨right'', .increment (renamed.read hvalue) inc' run', rest⟩
  | decrement hvalue hdec hnext ih =>
      intro result final same right renamed
      obtain ⟨right', dec', renamed'⟩ :=
        refs.decrement _ _ _ _ renamed (renamed.read_support _ _ hvalue) hdec
      obtain ⟨right'', run', rest⟩ := ih same renamed'
      exact ⟨right'', .decrement (renamed.read hvalue) dec' run', rest⟩
  | delete hvalue hdelete hnext ih =>
      intro result final same right renamed
      obtain ⟨right', delete', renamed'⟩ :=
        refs.delete renamed (renamed.read_support _ _ hvalue) hdelete
      obtain ⟨right'', run', rest⟩ := ih same renamed'
      exact ⟨right'', .delete (renamed.read hvalue) delete' run', rest⟩

/-- Entering a call's frame keeps the renaming: the frames have no locals. -/
theorem State.HeapRenamedOn.enter {rename : Address → Address} {dom : Address → Prop}
    {left right : State} (renamed : State.HeapRenamedOn rename dom left right) :
    State.HeapRenamedOn rename dom (Source.Model.enter left) (Source.Model.enter right) where
  injective := renamed.injective
  fresh := renamed.fresh
  read_eq _ := rfl
  read_support _ _ found := nomatch found
  heap_eq := renamed.heap_eq
  heap_support := renamed.heap_support
  absent := renamed.absent
  outside := renamed.outside
  next_eq := renamed.next_eq

/-- Returning from a call keeps the renaming: the caller's locals with the callee's heap, for the
same renaming and `dom` at the caller and at the end of the callee. -/
theorem State.HeapRenamedOn.leave {rename : Address → Address} {dom : Address → Prop}
    {caller right callee right' : State} (renamed : State.HeapRenamedOn rename dom caller right)
    (ended : State.HeapRenamedOn rename dom callee right') :
    State.HeapRenamedOn rename dom (Source.Model.leave caller callee)
      (Source.Model.leave right right') where
  injective := ended.injective
  fresh := ended.fresh
  read_eq := renamed.read_eq
  read_support := renamed.read_support
  heap_eq := ended.heap_eq
  heap_support := ended.heap_support
  absent := ended.absent
  outside := ended.outside
  next_eq := ended.next_eq

/-- **The closed calls keep the renaming**, for every program and every primitives whose let
primitives, reference effects and calls keep it. -/
theorem closedCall_heapRenames {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {primitives : Primitives} (lets : primitives.LetHeapRenaming)
    (refs : primitives.ReferenceEffectHeapRenaming)
    (calls : ∀ callee, HeapRenames (primitives.call callee)) (callee : Lean.Name) :
    HeapRenames (Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
      Source.Model.leave callee) := by
  intro rename dom left right left' values result renamed support run
  refine (run (fun f vs s s' r =>
      Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave f vs s s' r ∧
        ∀ (rename : Address → Address) (dom : Address → Prop) (right : State),
          State.HeapRenamedOn rename dom s right → (∀ value ∈ vs, Value.SupportIn dom value) →
          ∃ right' : State, Source.closedCall (rt := model primitives) P primitives.call
              Source.Model.enter Source.Model.leave f (vs.map (Value.rename rename)) right right'
              (Value.rename rename r) ∧
            State.HeapRenamedOn rename dom s' right' ∧ Value.SupportIn dom r) ?_ ?_).2
      rename dom right renamed support
  · intro f vs s s' r step
    refine ⟨Source.closedCall_prim step, ?_⟩
    intro rename dom right renamed support
    obtain ⟨right', step', rest⟩ := calls f renamed support step
    exact ⟨right', Source.closedCall_prim step', rest⟩
  · intro d mem body value vs s s₀ r s₁ bound exec
    have mono := Source.exec_mono
      (c := by
        exact Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave)
      (by intro _ _ _ _ _ step; exact step.1) exec
    refine ⟨Source.closedCall_body mem value bound mono, ?_⟩
    intro rename dom right renamed support
    obtain ⟨right₀, bind', renamed₀⟩ :=
      bindParams_heapRenamedOn (call := primitives.call) (call' := primitives.call) _ _ _ _ _
        renamed.enter support ((Source.bindParams_withCall primitives.call _ _ _).trans bound)
    obtain ⟨right₁, run', renamed₁, kept⟩ :=
      Exec.heapRenamedOn (call' := Source.closedCall (rt := model primitives) P primitives.call
          Source.Model.enter Source.Model.leave) lets refs
        (by
          intro _ _ _ _ _ _ _ _ renamed support step
          exact step.2 _ _ _ renamed support) exec rfl renamed₀
    exact ⟨Source.Model.leave right right₁, Source.closedCall_body mem value
      ((Source.bindParams_withCall primitives.call _ _ _).symm.trans bind') run',
      renamed.leave renamed₁, kept⟩

end CertiLean.Runtime

namespace CertiLean.Source.Model

open CertiLean.Runtime

/-- **The let primitives of `prims` other than calls keep the renaming**, at every arities of the
partial applications: the literals, partial applications, boxing and unboxing are the concrete
ones, and the closure applications, `reset` and `reuse` are empty. -/
theorem prims_letHeapRenaming (globals : GlobalInfo) :
    (prims.withPartialApply globals).LetHeapRenaming where
  literal := LiteralEvaluation.heapRenames RuntimeLimits.lean64
  partialApply := closurePartialApply.heapRenames globals
  applyClosure := by
    intro _ _ _ _ _ arguments _ _ _ step
    cases arguments <;> exact False.elim step
  reset _ := by
    intro _ _ _ _ _ _ _ _ _ step
    exact False.elim step
  reuse _ _ := by
    intro _ _ _ _ _ arguments _ _ _ step
    cases arguments <;> exact False.elim step
  box := BoxEvaluation.heapRenames .little
  unbox := UnboxEvaluation.heapRenames .little

/-- **The reference effects of `prims` keep the renaming**, at every arities of the partial
applications: they are the concrete `ReferenceDecrement` and `DeleteObject`. -/
theorem prims_referenceEffectHeapRenaming (globals : GlobalInfo) :
    (prims.withPartialApply globals).ReferenceEffectHeapRenaming :=
  .of_concrete rfl rfl

/-! ### The modeled externs -/

/-- A natural number representation with its address in `dom` is renamed with the state. -/
theorem NatRep.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {left right : State} {n : Nat} {value : Value}
    (rep : NatRep left n value) (renamed : State.HeapRenamedOn rename dom left right)
    (support : value.SupportIn dom) : NatRep right n (value.rename rename) := by
  rcases rep with ⟨small, rfl⟩ | ⟨large, address, object, rfl, found, payload⟩
  · exact .inl ⟨small, rfl⟩
  · exact .inr ⟨large, _, _, rfl, renamed.lookup support.kept_of_heap found,
      by simp [HeapObject.rename, payload, Payload.rename]⟩

/-- An integer representation with its address in `dom` is renamed with the state. -/
theorem IntRep.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {left right : State} {i : Int} {value : Value}
    (rep : IntRep left i value) (renamed : State.HeapRenamedOn rename dom left right)
    (support : value.SupportIn dom) : IntRep right i (value.rename rename) := by
  rcases rep with ⟨small, rfl⟩ | ⟨large, address, object, rfl, found, payload⟩
  · exact .inl ⟨small, rfl⟩
  · exact .inr ⟨large, _, _, rfl, renamed.lookup support.kept_of_heap found,
      by simp [HeapObject.rename, payload, Payload.rename]⟩

/-- Integer representations with their addresses in `dom` are renamed with the state. -/
theorem IntReps.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {left right : State} {integers : List Int} {values : List Value}
    (reps : IntReps left integers values) (renamed : State.HeapRenamedOn rename dom left right)
    (support : ∀ value ∈ values, value.SupportIn dom) :
    IntReps right integers (values.map (Value.rename rename)) := by
  induction reps with
  | nil => exact .nil
  | cons first _ more =>
      exact .cons (first.heapRenamedOn renamed (support _ List.mem_cons_self))
        (more fun value member => support value (List.mem_cons_of_mem _ member))

/-- A built `Int` result keeps the renaming. -/
theorem IntResult.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {left right left' : State} {i : Int} {result : Value}
    (built : IntResult left i left' result) (renamed : State.HeapRenamedOn rename dom left right) :
    ∃ right', IntResult right i right' (result.rename rename) ∧
      State.HeapRenamedOn rename dom left' right' ∧ result.SupportIn dom := by
  rcases built with ⟨small, rfl, rfl⟩ | ⟨large, rfl, rfl⟩
  · exact ⟨right, .inl ⟨small, rfl, rfl⟩, renamed, fun _ _ _ => rfl⟩
  · exact renamed.allocate_fixed (object := intObject i) (fun _ => rfl)
      (step := fun state state' value => IntResult state i state' value) (.inr ⟨large, rfl, rfl⟩)

/-- The result of `Int.ofNat` keeps the renaming. -/
theorem IntOfNatResult.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {left right left' : State} {n : Nat} {value result : Value}
    (built : IntOfNatResult left n value left' result)
    (renamed : State.HeapRenamedOn rename dom left right) (support : value.SupportIn dom) :
    ∃ right', IntOfNatResult right n (value.rename rename) right' (result.rename rename) ∧
      State.HeapRenamedOn rename dom left' right' ∧ result.SupportIn dom := by
  rcases built with ⟨range, rfl, rfl⟩ | ⟨low, high, rfl, rfl⟩
  · exact ⟨right, .inl ⟨range, rfl, rfl⟩, renamed, support⟩
  · exact renamed.allocate_fixed (object := HeapObject.initialMPZ n) (fun _ => rfl)
      (step := fun state state' built =>
        IntOfNatResult state n (value.rename rename) state' built) (.inr ⟨low, high, rfl, rfl⟩)

/-- The result of an `Int` step keeps the renaming: a retained argument is incremented, a built
result is allocated. -/
theorem IntOp.Result.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {op : IntOp} {values : List Value} {left right left' : State} {i : Int} {result : Value}
    (built : op.Result values left i left' result)
    (renamed : State.HeapRenamedOn rename dom left right)
    (support : ∀ value ∈ values, value.SupportIn dom) :
    ∃ right', op.Result (values.map (Value.rename rename)) right i right' (result.rename rename) ∧
      State.HeapRenamedOn rename dom left' right' ∧ result.SupportIn dom := by
  unfold IntOp.Result at built ⊢
  rw [IntOp.retained?_rename]
  cases retained : op.retained? values with
  | some address =>
      rw [retained] at built
      simp only [Option.map]
      obtain ⟨rfl, increment⟩ := built
      have kept : (Value.heap address).SupportIn dom := by
        obtain ⟨-, rfl⟩ := IntOp.retained?_some retained
        exact support _ List.mem_cons_self
      obtain ⟨right', increment', renamed'⟩ := increment.heapRenamedOn renamed kept
      exact ⟨right', ⟨rfl, increment'⟩, renamed', kept⟩
  | none =>
      rw [retained] at built
      simp only [Option.map]
      exact built.heapRenamedOn renamed

/-- The result of `Nat.mod` keeps the renaming: a retained dividend is incremented, a built
result is a literal. -/
theorem NatModResult.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {dividend divisor : Value} {left right left' : State} {n : Nat} {result : Value}
    (built : NatModResult dividend divisor left n left' result)
    (renamed : State.HeapRenamedOn rename dom left right) (support : dividend.SupportIn dom) :
    ∃ right', NatModResult (dividend.rename rename) (divisor.rename rename) right n right'
        (result.rename rename) ∧
      State.HeapRenamedOn rename dom left' right' ∧ result.SupportIn dom := by
  unfold NatModResult at built ⊢
  rw [natModRetained?_rename]
  cases retained : natModRetained? dividend divisor with
  | some address =>
      rw [retained] at built
      simp only [Option.map]
      obtain ⟨rfl, increment⟩ := built
      have kept : (Value.heap address).SupportIn dom := by
        rw [← natModRetained?_heap retained]
        exact support
      obtain ⟨right', increment', renamed'⟩ := increment.heapRenamedOn renamed kept
      exact ⟨right', ⟨rfl, increment'⟩, renamed', kept⟩
  | none =>
      rw [retained] at built
      simp only [Option.map]
      exact LiteralEvaluation.heapRenames _ _ renamed (values := []) nofun built

/-- The reference that `lean_nat_abs` takes and drops keeps the renaming. -/
theorem NatAbsKept.heapRenamedOn {rename : Address → Address} {dom : Address → Prop}
    {i : Int} {value : Value} {left right kept : State} (step : NatAbsKept i value left kept)
    (renamed : State.HeapRenamedOn rename dom left right) (support : value.SupportIn dom) :
    ∃ right', NatAbsKept i (value.rename rename) right right' ∧
      State.HeapRenamedOn rename dom kept right' := by
  cases value with
  | heap address =>
      change (if 0 ≤ i then ∃ middle, Increment (.heap address) 1 true false left middle ∧
        DecrementNonfinal (.heap address) true false none middle kept else kept = left) at step
      show ∃ right', (if 0 ≤ i then ∃ middle, Increment (.heap (rename address)) 1 true false
        right middle ∧ DecrementNonfinal (.heap (rename address)) true false none middle right'
        else right' = right) ∧ State.HeapRenamedOn rename dom kept right'
      by_cases nonnegative : 0 ≤ i
      · simp only [nonnegative, ↓reduceIte] at step ⊢
        obtain ⟨middle, increment, drop⟩ := step
        obtain ⟨middle', increment', renamed'⟩ := increment.heapRenamedOn renamed support
        obtain ⟨right', drop', renamed''⟩ := drop.heapRenamedOn renamed' support
        exact ⟨right', ⟨middle', increment', drop'⟩, renamed''⟩
      · simp only [nonnegative, ↓reduceIte] at step ⊢
        subst step
        exact ⟨right, rfl, renamed⟩
  | tagged _ | scalar _ =>
      change kept = left at step
      subst step
      exact ⟨right, rfl, renamed⟩

/-- **The modeled externs keep the renaming**, for every extern, every renaming and `dom`: every
step of `Prim` reads its arguments through `NatRep`, `IntRep` and the words of scalars, changes
the counts of objects of `dom` and allocates objects without addresses. -/
theorem Prim.heapRenames (name : Lean.Name) : HeapRenames (Prim name) := by
  intro rename dom left right left' values result renamed support step
  induction step generalizing right with
  | natAdd ha hb hr =>
      obtain ⟨right', hr', renamed', image⟩ := LiteralEvaluation.heapRenames _ _ renamed support hr
      exact ⟨right', .natAdd (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))) hr', renamed', image⟩
  | natSub ha hb hr =>
      obtain ⟨right', hr', renamed', image⟩ := LiteralEvaluation.heapRenames _ _ renamed support hr
      exact ⟨right', .natSub (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))) hr', renamed', image⟩
  | natMul ha hb hr =>
      obtain ⟨right', hr', renamed', image⟩ := LiteralEvaluation.heapRenames _ _ renamed support hr
      exact ⟨right', .natMul (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))) hr', renamed', image⟩
  | natDecEq ha hb =>
      exact ⟨right, .natDecEq (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))), renamed, fun _ _ _ => rfl⟩
  | natDecLt ha hb =>
      exact ⟨right, .natDecLt (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))), renamed, fun _ _ _ => rfl⟩
  | natDecLe ha hb =>
      exact ⟨right, .natDecLe (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))), renamed, fun _ _ _ => rfl⟩
  | intDecEq ha hb =>
      exact ⟨right, .intDecEq (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))), renamed, fun _ _ _ => rfl⟩
  | intDecLt ha hb =>
      exact ⟨right, .intDecLt (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))), renamed, fun _ _ _ => rfl⟩
  | intDecLe ha hb =>
      exact ⟨right, .intDecLe (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))), renamed, fun _ _ _ => rfl⟩
  | intOfNat ha hr =>
      have first := support _ List.mem_cons_self
      obtain ⟨right', hr', renamed', image⟩ := hr.heapRenamedOn renamed first
      exact ⟨right', .intOfNat (ha.heapRenamedOn renamed first) hr', renamed', image⟩
  | intArith reps eval hr =>
      obtain ⟨right', hr', renamed', image⟩ := hr.heapRenamedOn renamed support
      exact ⟨right', .intArith (reps.heapRenamedOn renamed support) eval hr', renamed', image⟩
  | usizeToNat small => exact ⟨right, .usizeToNat small, renamed, fun _ _ _ => rfl⟩
  | uint64ToNat small => exact ⟨right, .uint64ToNat small, renamed, fun _ _ _ => rfl⟩
  | objTagNat read =>
      exact ⟨right, .objTagNat ((renamed.objectTag?_eq (support _ (by simp))).trans read),
        renamed, fun _ _ _ => rfl⟩
  | uintToNat named word => exact ⟨right, .uintToNat named word, renamed, fun _ _ _ => rfl⟩
  | uintOfNat named small => exact ⟨right, .uintOfNat named small, renamed, fun _ _ _ => rfl⟩
  | intOfInt named small => exact ⟨right, .intOfInt named small, renamed, fun _ _ _ => rfl⟩
  | uintOfBitVec named small =>
      exact ⟨right, .uintOfBitVec named small, renamed, fun _ _ _ => rfl⟩
  | row found =>
      obtain ⟨_, _, _, -, -, -, rfl⟩ := rowCall?_eq_some found
      exact ⟨right, .row (by rw [rowCall?_rename]; exact found), renamed, fun _ _ _ => rfl⟩
  | cAlias named other _ more =>
      obtain ⟨right', aliased, renamed', image⟩ := more renamed support
      exact ⟨right', .cAlias named other aliased, renamed', image⟩
  | natDiv ha hb hr =>
      obtain ⟨right', hr', renamed', image⟩ := LiteralEvaluation.heapRenames _ _ renamed support hr
      exact ⟨right', .natDiv (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))) hr', renamed', image⟩
  | natLand ha hb hr =>
      obtain ⟨right', hr', renamed', image⟩ := LiteralEvaluation.heapRenames _ _ renamed support hr
      exact ⟨right', .natLand (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))) hr', renamed', image⟩
  | natLor ha hb hr =>
      obtain ⟨right', hr', renamed', image⟩ := LiteralEvaluation.heapRenames _ _ renamed support hr
      exact ⟨right', .natLor (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))) hr', renamed', image⟩
  | natXor ha hb hr =>
      obtain ⟨right', hr', renamed', image⟩ := LiteralEvaluation.heapRenames _ _ renamed support hr
      exact ⟨right', .natXor (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))) hr', renamed', image⟩
  | natShiftRight ha hb guard hr =>
      obtain ⟨right', hr', renamed', image⟩ := LiteralEvaluation.heapRenames _ _ renamed support hr
      exact ⟨right', .natShiftRight (ha.heapRenamedOn renamed (support _ (by simp)))
        (hb.heapRenamedOn renamed (support _ (by simp))) guard hr', renamed', image⟩
  | natMod ha hb hr =>
      have first := support _ List.mem_cons_self
      obtain ⟨right', hr', renamed', image⟩ := hr.heapRenamedOn renamed first
      exact ⟨right', .natMod (ha.heapRenamedOn renamed first)
        (hb.heapRenamedOn renamed (support _ (by simp))) hr', renamed', image⟩
  | intNatAbs ha hk hr =>
      have first := support _ List.mem_cons_self
      obtain ⟨middle, hk', renamedMiddle⟩ := hk.heapRenamedOn renamed first
      obtain ⟨right', hr', renamed', image⟩ :=
        LiteralEvaluation.heapRenames _ _ renamedMiddle support hr
      exact ⟨right', .intNatAbs (ha.heapRenamedOn renamed first) hk' hr', renamed', image⟩

/-- **The closed calls over the modeled externs keep the renaming**, for every program and every
arities of the partial applications: the calls of `prims.closeCallsAt globals P`. -/
theorem prims_closeCallsAt_heapRenames (globals : GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) :
    ∀ callee, HeapRenames ((prims.closeCallsAt globals P).call callee) :=
  closedCall_heapRenames (P := P) (prims_letHeapRenaming globals)
    (prims_referenceEffectHeapRenaming globals) Prim.heapRenames

/-- **A closed call beside a cell runs from the compact state**, for every program, every arities
of the partial applications, every state at `CellOut` with no local at the cell, every callee and
all arguments other than `.heap cell`: the call runs from the state without the cell to an outcome
without the cell that gives the outcome with the object put back, and from the compact state on
the renamed arguments to the renamed result, with the two outcomes related and a result other
than `.heap cell`. -/
theorem prims_closeCallsAt_compactCall (globals : GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) {callee : Lean.Name} {arguments : List Value}
    {state state' : State} {result : Value} {cell : Address} {object : HeapObject}
    (out : state.CellOut cell object) (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell))
    (away : ∀ value ∈ arguments, value ≠ .heap cell)
    (run : (prims.closeCallsAt globals P).call callee arguments state state' result) :
    ∃ erased' compact', (prims.closeCallsAt globals P).call callee
        (arguments.map (Value.rename (compactAddress cell)))
        ((state.eraseObject cell).compactCell cell) compact'
        (result.rename (compactAddress cell)) ∧
      State.HeapRenamedOn (compactAddress cell) (· ≠ cell) erased' compact' ∧
      result ≠ .heap cell ∧ erased'.heap cell = none ∧ state.next ≤ erased'.next ∧
      state' = { erased' with heap := erased'.heap.insert cell object } := by
  obtain ⟨erased', erasedRun, gone, nextLe, restored⟩ :=
    prims_closeCallsAt_frameOut globals P callee arguments state state' result cell object
      out.lookup out.belowNext away out.edges out.synchronous run
  obtain ⟨compact', compactRun, renamed, support⟩ :=
    prims_closeCallsAt_heapRenames globals P callee (out.heapRenamedOn_compactCell locals)
      (fun value member => Value.supportIn_ne (away value member)) erasedRun
  refine ⟨erased', compact', compactRun, renamed, ?_, gone, nextLe, restored⟩
  intro same
  subst same
  exact support.kept_of_heap rfl

end CertiLean.Source.Model
