/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.WrittenCall
public import CertiLean.Tactic.Certify.Route.WrittenData
public import CertiLean.Tactic.Certify.Route.FieldExecution
import all CertiLean.Tactic.Certify.Route.FieldExecution
import all CertiLean.EndToEnd.Claim.Retained.Traversal
import all CertiLean.EndToEnd.Claim.Retained.AfterAllocation
import all CertiLean.EndToEnd.Claim.Retained.Layout
import all CertiLean.EndToEnd.Claim.Retained.Binding
import all Lean.Compiler.LCNF.Basic

/-! # Source execution for mixed constructor stores -/

@[expose] public section
namespace CertiLean.EndToEnd.Written
open Lean Lean.Compiler.LCNF CertiLean.Runtime CertiLean.Source.Claim
open CertiLean.CompCert.V318.Concrete.Runtime (ScalarSetChain)

universe u

/-- A scalar read at a selected slot uses the real injected scalar word.
The source argument list must have a corresponding placeholder. -/
private theorem inject_scalar {xs : Mixed.Slots} {vs : List Value} {n : Nat} {v : Scalar}
    (lt : n < vs.length) (hit : xs[n]? = some (some v)) :
    (Mixed.inject xs vs)[n]? = some (.scalar v) := by
  induction n generalizing xs vs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases hit
      cases vs with
      | nil => contradiction
      | cons => rfl
  | succ n ih =>
    cases xs with
    | nil => simp at hit
    | cons x xs =>
      cases vs with
      | nil => contradiction
      | cons v vs => cases x <;> exact ih (Nat.lt_of_succ_lt_succ lt) hit

/-- Execute the allocation and write in sequence. Even repeated
arguments remain readable after the store at the new address. -/
private theorem runStore {S : Type u} (slot : Slot S) (z : S) {fields : List Image}
    {p : Primitives} (little : p.byteOrder = .little)
    {s entry : State} {d : LetDecl .impure} {c : CtorInfo} {xs : Array (Arg .impure)}
    {y : FVarId} {type : Expr} {vs : List Value}
    (ctor : d.value = .ctor c xs) (size : c.size = fields.length)
    (width : c.ssize = slot.size) (zero : c.usize = 0) (positive : 0 < c.ssize)
    (matchingType : (slot.scalar z).MatchesType type)
    (distinct : y.name ≠ d.fvarId.name)
    (read : entry.read y = some (.scalar (slot.scalar z)))
    (eval : EvalArgs (model p) entry xs.toList vs)
    (all : List.Forall₂ (fun v i => ∃ n, Traversal.Ready true n entry v i) vs fields) :
    ∃ v last, Exec (model p) .empty entry (code d c.size y type) (.returned v last) ∧
      SourceRead c.cidx fields (slot.bytes z) (Source.Model.leave s last) v := by
  let obj := HeapObject.initialConstructor c vs
  let alloc := entry.allocateConstructor c vs
  let next := alloc.1.write d.fvarId alloc.2
  let newObj := obj.withScalarBytes 0 (slot.bytes z)
  let last := next.replaceObject entry.next newObj
  have cell : next.heap entry.next = some obj := State.allocateConstructor_lookup entry c vs
  have typed : EvalLet (model p) entry d.type d.value alloc.1 alloc.2 := by
    rw [ctor]
    refine .constructor eval ?_
    have ns : c.isScalar = false := by simp [CtorInfo.isScalar, CtorInfo.isRef, positive]
    change ConstructorAllocation c vs entry alloc.1 alloc.2
    simp [ConstructorAllocation, ns, alloc]
  have scalar : next.read y = some (.scalar (slot.scalar z)) := by
    unfold next
    rw [State.read_write]
    simp only [distinct, ↓reduceIte]
    exact read
  have writeStep : ScalarSet p.byteOrder alloc.2 c.size 0 (.scalar (slot.scalar z)) type next last := by
    refine .constructor cell rfl ?_ matchingType ?_ ?_
    · simp [zero, size, all.length_eq]
    · rw [little]
      exact slot.stored z
    · simp [width, slot.width]
  refine ⟨alloc.2, last, .letStep typed (.scalarSet (Source.Model.read_write_same ..)
    scalar writeStep (.return (Source.Model.read_write_same ..))), ?_⟩
  obtain ⟨n, after⟩ := Traversal.fields_after all
  refine ⟨entry.next, newObj, vs, n, rfl, ?_, rfl, ?_, all.length_eq, ?_⟩
  · change (next.heap.insert entry.next newObj) entry.next = _
    simp [Heap.insert]
  · simp [newObj, obj, HeapObject.withScalarBytes, HeapObject.initialConstructor, zero,
      replaceRange, width, slot.width]
  · refine after n (Nat.le_refl _) _ ⟨Nat.le_succ _, ?_⟩
    intro a lt
    change (next.heap.insert entry.next newObj) a = _
    rw [Heap.insert_other _ _ _ _ (Nat.ne_of_lt lt)]
    exact State.allocate_preserves_lookup entry obj a (Nat.ne_of_lt lt)


/-- A candidate site extracted from a body. Only the equations in
`Checked` license an execution. -/
structure Site where
  decl : LetDecl .impure
  info : CtorInfo
  args : Array (Arg .impure)
  scalar : FVarId
  type : Expr
deriving Inhabited

def site : Code .impure → Site
  | .let d (.sset _ _ _ y type _) => match d.value with
    | .ctor c xs => ⟨d, c, xs, y, type⟩
    | _ => default
  | _ => default

/-- Identify the object operands by binding the same parameter list used
for the scalar arguments. Scalar placeholders never become object operands. -/
@[no_expose] def objects (params : List (Param .impure)) (slots : Mixed.Slots)
    (roots : List RootImage) (xs : Array (Arg .impure)) : Option (List Image) :=
  Traversal.arguments
    (FieldLayout.complete (FieldLayout.parametersAt params
      (FieldLayout.views slots (roots.map FieldLayout.Root.full)))) xs.toList

/-- All operands, assignment targets, layout counts, types and offsets
are checked against the recorded LCNF body. -/
structure Checked (params : List (Param .impure)) (slots : Mixed.Slots)
    (roots : List RootImage) (body : Code .impure) (loc : Site) (index tag : Nat)
    (images : List Image) (scalar : Scalar) (width : Nat) : Prop where
  shape : body = code loc.decl loc.info.size loc.scalar loc.type
  ctor : loc.decl.value = .ctor loc.info loc.args
  store : ScalarSetChain.strip loc.decl.fvarId
    (.sset loc.decl.fvarId loc.info.size 0 loc.scalar loc.type (.return loc.decl.fvarId)) =
    .return loc.decl.fvarId
  position : parameterSlot loc.scalar params = some index
  inBounds : decide (index < roots.length) = true
  word : slots[index]? = some (some scalar)
  distinct : decide (loc.scalar.name ≠ loc.decl.fvarId.name) = true
  type : scalar.impureType = loc.type
  fields : objects params slots roots loc.args = some images
  size : loc.info.size = images.length
  area : loc.info.ssize = width
  noWords : loc.info.usize = 0
  present : decide (0 < loc.info.ssize) = true
  small : decide (loc.info.ssize < 8) = true
  tag : loc.info.cidx = tag

/-- From every initial layout execute the actual allocation and setter.
The readback uses the heap after returning to the caller. -/
theorem Checked.exec {S : Type u} {slot : Slot S} {z : S}
    {params : List (Param .impure)} {slots : Mixed.Slots}
    {roots : List RootImage} {body : Code .impure} {loc : Site} {index tag : Nat}
    {images : List Image} {program : CompCert.V318.Concrete.CheckedProgram}
    {state entry : State} {args : List Value} {p : Primitives}
    (valid : Checked params slots roots body loc index tag images (slot.scalar z) slot.size)
    (little : p.byteOrder = .little)
    (layout : InitialLayout program ((rootImages roots).map Image.tree) state args)
    (bound : bindParams (model p) params (Mixed.inject slots args) (Source.Model.enter state) =
      some entry) :
    ∃ v last, Exec (model p) .empty entry body (.returned v last) ∧
      SourceRead tag images (slot.bytes z) (Source.Model.leave state last) v := by
  have shaped : InitialLayout program (FieldLayout.forest
      (roots.map FieldLayout.Root.full)).trees state args := by
    simpa [FieldLayout.forest, List.map_map, Function.comp_def, FieldLayout.Root.tree,
      rootImages] using layout
  have placed := FieldLayout.initial slots shaped
  have reads := FieldLayout.reads_bound (fun _ _ h => FieldLayout.slot_read placed h) bound
  obtain ⟨vs, eval, all⟩ := Traversal.eval_arguments (p := p) reads.complete valid.fields
  have arity : args.length = roots.length := by
    obtain ⟨_, _, start, objs, _, _, laid⟩ := layout
    have len := ArgumentTree.layoutAll_length
      (CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf start.sourceNext objs)
      ((rootImages roots).map Image.tree)
    rw [laid] at len
    simpa [rootImages] using len
  have lt : index < args.length := arity.symm ▸ of_decide_eq_true valid.inBounds
  obtain ⟨_, localRead⟩ := binding bound loc.scalar
  rw [valid.position] at localRead
  rw [valid.shape, ← valid.tag]
  exact runStore slot z little valid.ctor valid.size valid.area valid.noWords
    (of_decide_eq_true valid.present) valid.type (of_decide_eq_true valid.distinct)
    (localRead.trans (inject_scalar lt valid.word)) eval all

end CertiLean.EndToEnd.Written
