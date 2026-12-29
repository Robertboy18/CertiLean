/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.Retained.Binding
import all CertiLean.EndToEnd.Claim.Retained.Layout
import all CertiLean.EndToEnd.Claim.Retained.Binding

/-! # Stable object readback through fresh allocations

A successful readback alone allows pointers at the next allocation
address. The stronger invariant holds in every extension preserving
the older cells. This follows from the actual argument layout and
survives projections, retains and arbitrary constructor allocations.
It imposes no well-formedness condition on unrelated heap objects.
-/

@[expose] public section
namespace CertiLean.Source.Claim.Traversal
open Lean Lean.Compiler.LCNF CertiLean.Runtime

/-- Ordinary readback suffices when the traversal does not allocate.
For an allocating traversal, every later heap keeping the cells below
the current frontier must give the same readback. -/
def Ready (fresh : Bool) (n : Nat) (s : State) (v : Value) (i : Image) : Prop :=
  match fresh with
  | false => Image.read? n s v = some i
  | true => ∀ t : State, s.next ≤ t.next →
      (∀ a, a < s.next → t.heap a = s.heap a) → Image.read? n t v = some i

variable {fresh : Bool} {n : Nat} {s t : State} {v : Value} {i : Image}

/-- A stable readback holds in the current heap. -/
theorem Ready.read (h : Ready fresh n s v i) : Image.read? n s v = some i := by
  cases fresh
  · exact h
  · exact h s (Nat.le_refl _) (fun _ _ => rfl)

/-- Changing the local frame preserves both kinds of readback. -/
theorem Ready.locals (h : Ready fresh n s v i) (heap : t.heap = s.heap)
    (front : t.next = s.next) : Ready fresh n t v i := by
  cases fresh
  · exact (congrFun (Image.read?_heap_eq heap n) v).trans h
  · intro u le keep
    rw [front] at le keep
    exact h u le (fun a lt => (keep a lt).trans (congrFun heap a))

/-- A fresh allocation extends the part of the heap kept for later reads. -/
theorem Ready.allocate (h : Ready true n s v i) (o : HeapObject) :
    Ready true n (s.allocate o).1 v i := by
  intro u le keep
  have later := (keeps_allocate s o).trans (u := u) ⟨le, keep⟩
  exact h u later.1 later.2

/-- A retain only changes a reference count. For an older cell, restore
that count in the extended heap and use readback invariance. A count
outside the old heap is irrelevant to the extension condition. -/
theorem Ready.inc {x : Value} {count : Nat} {check persistent : Bool}
    (h : Ready fresh n s v i) (inc : Increment x count check persistent s t) :
    Ready fresh n t v i := by
  cases fresh
  · exact (congrFun (Image.read?_increment inc n) v).trans h
  cases inc with
  | taggedChecked | persistent => exact h
  | heap found =>
    rename_i old a
    intro u le keep
    by_cases lt : a < s.next
    · have updated : u.heap a = some (old.withReferences (old.header.references.increment count)) := by
        rw [keep a lt]
        simp [State.replaceObject, Heap.insert]
      rw [← Image.read?_withReferences updated old.header.references n]
      refine h (u.replaceObject a old) le ?_
      intro b below
      by_cases eq : b = a
      · simp [State.replaceObject, Heap.insert, eq, found]
      · simpa [State.replaceObject, Heap.insert, eq] using keep b below
    · refine h u le ?_
      intro b below
      have ne : b ≠ a := fun eq => lt (eq ▸ below)
      simpa [State.replaceObject, Heap.insert, ne] using keep b below

/-- If a field can be projected, its parent lies below the frontier.
Otherwise replacing the parent by an empty object in a later heap would
destroy the field. The projected child thus inherits the invariant. -/
theorem Ready.field {tag index : Nat} {fields : List Image}
    (h : Ready fresh (n + 1) s v (.ctor tag fields)) (slot : fields[index]? = some i) :
    ∃ w, ObjectProjection index v s s w ∧ Ready fresh n s w i := by
  obtain ⟨a, header, fs, w, rfl, obj, found, held⟩ := Image.read?_field h.read slot
  refine ⟨w, .constructor obj rfl found, ?_⟩
  cases fresh
  · exact held
  have lt : a < s.next := by
    apply Classical.byContradiction
    intro outside
    let empty := HeapObject.initialConstructor (Image.treeInfo 0 0) []
    have stable := h (s.replaceObject a empty) (Nat.le_refl _) (by
      intro b below
      have ne : b ≠ a := fun eq => outside (eq ▸ below)
      simp [State.replaceObject, Heap.insert, ne])
    obtain ⟨_, _, _, _, addr, cell, hit, _⟩ := Image.read?_field stable slot
    cases addr
    simp [State.replaceObject, Heap.insert, empty, HeapObject.initialConstructor, Image.treeInfo] at cell
    obtain ⟨rfl, rfl⟩ := cell
    simp at hit
  intro t le keep
  obtain ⟨_, _, _, _, addr, cell, hit, read⟩ := Image.read?_field (h t le keep) slot
  cases addr
  rw [keep a lt, obj] at cell
  cases cell
  rw [found] at hit
  cases hit
  exact read

/-- A layout is stable below its own frontier. Recover that stronger
property for a bound parameter, at the depth used for the entire forest. -/
theorem ready_bound {program : CompCert.V318.Concrete.CheckedProgram}
    {p : Primitives} {params : List (Param .impure)} {state entry : State}
    {args : List Value} {images : List Image} {k : Nat} {x : FVarId}
    (fit : ∀ child ∈ images, child.Buildable n)
    (slot : parameterSlot x params = some k) (field : images[k]? = some i)
    (layout : EndToEnd.InitialLayout program (images.map Image.tree) state args)
    (bound : bindParams (model p) params args (Model.enter state) = some entry) :
    ∃ v, entry.read x = some v ∧ Ready fresh n entry v i := by
  obtain ⟨v, localRead, read⟩ := Image.read_bound fit slot field layout bound
  refine ⟨v, localRead, ?_⟩
  cases fresh
  · exact read
  intro t le kept
  obtain ⟨_, _, alloc, objects, _, _, laid⟩ := layout
  have stable := (fields_laidOut n images (fun j mem => image_laidOut (fit j mem))
    (CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf alloc.sourceNext objects)).2
  rw [laid] at stable
  obtain ⟨heap, load⟩ := binding bound x
  rw [slot] at load
  have front : entry.next = state.next := by
    exact (State.heap_next_of_bindParams (state := Model.enter state) bound).2
  have keep : Keeps state t :=
    Keeps.trans (t := entry) ⟨Nat.le_of_eq front.symm, fun _ _ => congrFun heap _⟩ ⟨le, kept⟩
  obtain ⟨w, hit, read⟩ := Image.readAll_getElem? (stable _ keep) _ _ field
  change args[k]? = some w at hit
  change entry.read x = args[k]? at load
  rw [← load, localRead] at hit
  cases hit
  exact read

/-- A successful bounded read is unchanged by increasing the depth.
The field values may have been projected from different depths. -/
private theorem deeper {m : Nat} (le : n ≤ m) (hit : Image.read? n s v = some i) :
    Image.read? m s v = some i := by
  induction n generalizing m v i with
  | zero => cases hit
  | succ n ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      cases v with
      | scalar => cases hit
      | tagged => exact hit
      | heap a =>
        rw [Image.read?.eq_3] at hit ⊢
        split at hit <;> try contradiction
        rename_i header fields cell
        obtain ⟨xs, read, rfl⟩ := Option.map_eq_some_iff.mp hit
        refine Option.map_eq_some_iff.mpr ⟨xs, ?_, rfl⟩
        clear cell hit
        induction fields generalizing xs with
        | nil => exact read
        | cons v vs rest =>
          rw [Image.readAll] at read
          split at read <;> try contradiction
          rename_i _ _ hv hs
          cases read
          rw [Image.readAll, ih (Nat.le_of_succ_le_succ le) hv, rest _ hs]

/-- All operands are readable at a common depth in every later heap. -/
private theorem fields_after {vs : List Value} {is : List Image}
    (all : List.Forall₂ (fun v j => ∃ n, Ready true n s v j) vs is) :
    ∃ n, ∀ m, n ≤ m → ∀ t, Keeps s t → Image.readAll (Image.read? m t) vs = some is := by
  induction all with
  | nil => exact ⟨0, fun _ _ _ _ => rfl⟩
  | cons head _ ih =>
    obtain ⟨k, h⟩ := head
    obtain ⟨n, tail⟩ := ih
    refine ⟨max k n, fun m le t keep => ?_⟩
    have a := Nat.le_trans (Nat.le_max_left k n) le
    have b := Nat.le_trans (Nat.le_max_right k n) le
    rw [Image.readAll, deeper a (h t keep.1 keep.2), tail m b t keep]

/-- A constructor allocation records the fields in order. Its result can
in turn be retained, projected or used as an operand of later allocations. -/
theorem allocate {p : Primitives} {d : LetDecl .impure} {c : CtorInfo}
    {args : Array (Arg .impure)} {vs : List Value} {is : List Image}
    (rhs : d.value = .ctor c args) (ns : c.isScalar = false) (u : c.usize = 0) (z : c.ssize = 0)
    (eval : EvalArgs (model p) s args.toList vs)
    (all : List.Forall₂ (fun v j => ∃ n, Ready true n s v j) vs is) :
    let alloc := s.allocateConstructor c vs
    EvalLet (model p) s d.type d.value alloc.1 alloc.2 ∧
      ∃ n, Ready true n alloc.1 alloc.2 (.ctor c.cidx is) := by
  constructor
  · rw [rhs]
    refine .constructor eval ?_
    change ConstructorAllocation c vs s (s.allocateConstructor c vs).1 (s.allocateConstructor c vs).2
    simp [ConstructorAllocation, ns]
  obtain ⟨m, after⟩ := fields_after all
  refine ⟨m + 1, ?_⟩
  intro t le keep
  have later : Keeps (s.allocateConstructor c vs).1 t := ⟨le, keep⟩
  have cell := (later.2 s.next (Nat.lt_succ_self _)).trans
    (State.allocateConstructor_lookup s c vs)
  change Image.read? (m+1) t (.heap s.next) = some _
  rw [Image.read?.eq_3, cell]
  simp only [HeapObject.initialConstructor, u, z, List.replicate_zero]
  rw [after m (Nat.le_refl _) t ((keeps_allocate _ _).trans later)]
  rfl

end CertiLean.Source.Claim.Traversal
