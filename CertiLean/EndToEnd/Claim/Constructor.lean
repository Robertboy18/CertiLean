/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.RetainedRoute
import all CertiLean.EndToEnd.Claim.Retained.Layout
import all CertiLean.EndToEnd.Claim.Retained.Binding

/-! # Read back a fresh constructor from an arbitrary forest of arguments -/

@[expose] public section
namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF CertiLean.Runtime
attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- Evaluate a list of argument slots at both the symbolic and runtime levels. -/
def operandValues {α : Type} (ps : List (Param .impure)) (values : List α) :
    List (Arg .impure) → Option (List α)
  | [] => some []
  | .fvar x :: xs => do
    let index ← parameterSlot x ps
    let field ← values[index]?
    return field :: (← operandValues ps values xs)
  | _ => none

/-- A successful symbolic argument selection realizes the corresponding action
on the bound values and preserves any relation on individual slots. -/
private theorem operands_read {α : Type} {p : Primitives}
    {ps : List (Param .impure)} {values : List α} {args : List Value} {s entry : State}
    {xs : List (Arg .impure)} {passed : List α} {R : α → Value → Prop}
    (bound : bindParams (model p) ps args s = some entry)
    (rel : ∀ (j : Nat) a, values[j]? = some a → ∃ v, args[j]? = some v ∧ R a v)
    (selection : operandValues ps values xs = some passed) :
    ∃ vs : List Value, EvalArgs (model p) entry xs vs ∧ vs.length = passed.length ∧
      ∀ (j : Nat) a, passed[j]? = some a → ∃ v, vs[j]? = some v ∧ R a v := by
  induction xs generalizing passed with
  | nil =>
    cases selection
    exact ⟨[], .nil, rfl, by simp⟩
  | cons x xs ih =>
    cases x with
    | type _ h => cases h
    | erased => contradiction
    | fvar x =>
      simp only [operandValues, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at selection
      obtain ⟨idx, slot, a, selected, tail, rest, rfl⟩ := selection
      obtain ⟨v, found, related⟩ := rel idx a selected
      obtain ⟨vs, steps, len, reads⟩ := ih rest
      obtain ⟨_, read⟩ := binding bound x
      rw [slot] at read
      refine ⟨v :: vs, .cons (.fvar (read.trans found)) steps, congrArg Nat.succ len, ?_⟩
      rintro (_ | j) b hb
      · cases hb; exact ⟨v, rfl, related⟩
      · exact reads j b hb

/-- The same argument words give the same images after allocating the parent.
The bound is uniform across all fields, including repeated slots. -/
private theorem fields_read {program : CompCert.V318.Concrete.CheckedProgram}
    {primitives : Primitives} {params : List (Param .impure)}
    {state entry : State} {args : List Value} {images : List Image} {depth : Nat}
    (fit : ∀ child ∈ images, child.Buildable depth)
    (layout : EndToEnd.InitialLayout program (images.map Image.tree) state args)
    (bound : bindParams (model primitives) params args (Model.enter state) = some entry)
    {xs : List (Arg .impure)} {fields : List Image}
    (found : operandValues params images xs = some fields) :
    ∃ vs : List Value, EvalArgs (model primitives) entry xs vs ∧
      ∀ t, Keeps entry t → Image.readAll (Image.read? depth t) vs = some fields := by
  obtain ⟨_, _, alloc, objects, _, _, laid⟩ := layout
  have reads := (fields_laidOut depth images (fun i h => image_laidOut (fit i h))
    (CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf alloc.sourceNext objects)).2
  have he : entry.heap = state.heap ∧ entry.next = state.next :=
    State.heap_next_of_bindParams (state := Model.enter state) bound
  have keep : Keeps state entry := ⟨Nat.le_of_eq he.2.symm, fun a _ => congrFun he.1 a⟩
  have related (j : Nat) (a : Image) (member : images[j]? = some a) :
      ∃ v, args[j]? = some v ∧ ∀ t, Keeps entry t → Image.read? depth t v = some a := by
    obtain ⟨v, hv, _⟩ := Image.readAll_getElem? (readAll_of_layout fit laid) _ _ member
    refine ⟨v, hv, ?_⟩
    intro t later
    have h := reads t (by rw [laid]; exact keep.trans later)
    rw [laid] at h
    obtain ⟨w, hw, val⟩ := Image.readAll_getElem? h _ _ member
    have eq := Option.some.inj (hv.symm.trans hw)
    exact eq.symm ▸ val
  obtain ⟨vs, steps, len, rel⟩ := operands_read
    (R := fun a v => ∀ t, Keeps entry t → Image.read? depth t v = some a)
    bound related found
  refine ⟨vs, steps, ?_⟩
  intro t later
  clear steps found
  induction fields generalizing vs with
  | nil => have := List.eq_nil_of_length_eq_zero len; subst vs; rfl
  | cons i is ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨w, hw, first⟩ := rel 0 i rfl
      have eq : v = w := Option.some.inj hw
      subst w
      have rest := ih vs (Nat.succ.inj len) (fun j => rel (j+1))
      simp only [Image.readAll, first t later, rest]

/-- Check the complete body, including the returned variable and the absence of scalar slots. -/
def constructed? (params : List (Param .impure)) (images : List Image) :
    Code .impure → Option Image
  | .let d (.return x) => do
    let .ctor c xs _ := d.value | none
    if x.name = d.fvarId.name then
      if !c.isScalar && c.usize == 0 && c.ssize == 0 then
        return .ctor c.cidx (← operandValues params images xs.toList)
      else none
    else none
  | _ => none

/-- Every successful check supplies an execution and an exact readback in
the caller's final heap. The argument types need not coincide. -/
theorem exec_constructed {program : CompCert.V318.Concrete.CheckedProgram}
    {primitives : Primitives} {params : List (Param .impure)}
    {state entry : State} {args : List Value} {images : List Image} {depth : Nat}
    {B : Type} {encoding : Encoding B} {b : B} {code : Code .impure}
    (fit : ∀ child ∈ images, child.Buildable depth)
    (computed : constructed? params images code = some (encoding.image b))
    (layout : EndToEnd.InitialLayout program (images.map Image.tree) state args)
    (bound : bindParams (model primitives) params args (Model.enter state) = some entry) :
    ∃ result bodyState, Exec (model primitives) .empty entry code (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  unfold constructed? at computed
  split at computed
  · rename_i d x
    split at computed <;> try contradiction
    rename_i c xs _ rhs
    split at computed <;> try contradiction
    rename_i same
    have eq : x = d.fvarId := congrArg FVarId.mk same
    subst x
    split at computed <;> try contradiction
    rename_i good
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at good
    obtain ⟨⟨ns, u⟩, s⟩ := good
    obtain ⟨fields, h, ans⟩ := Option.bind_eq_some_iff.mp computed
    have computed : Image.ctor c.cidx fields = encoding.image b := Option.some.inj ans
    obtain ⟨vs, eval, read⟩ := fields_read fit layout bound h
    let alloc := entry.allocateConstructor c vs
    have step : EvalLet (model primitives) entry d.type d.value alloc.1 alloc.2 := by
      rw [rhs]
      refine .constructor eval ?_
      change ConstructorAllocation c vs entry alloc.1 alloc.2
      simp [ConstructorAllocation, ns, alloc]
    refine ⟨alloc.2, alloc.1.write d.fvarId alloc.2,
      .letStep step (.return (Model.read_write_same ..)), depth + 1, ?_⟩
    rw [Image.read?_heap_eq (s := alloc.1)
      (t := Model.leave state (alloc.1.write d.fvarId alloc.2)) rfl]
    change Image.read? (depth + 1) (entry.allocateConstructor c vs).1 (.heap entry.next) =
      some (encoding.image b)
    rw [Image.read?.eq_3, State.allocateConstructor_lookup entry c vs, ← computed]
    simp only [HeapObject.initialConstructor, u, s, List.replicate_zero]
    rw [read (entry.allocateConstructor c vs).1 (keeps_allocate entry (HeapObject.initialConstructor c vs))]
    rfl
  · contradiction

open CompCert.V318 Concrete Concrete.Runtime CertiLean.EndToEnd
universe u v

/-- One represented input. A type may use different representations for different
values. The interpretation must determine this argument whenever two images of the same
word in memory are read. -/
structure ObjectArgument {A : Type u} (a : A) where
  image : Image
  fits : image.Fits
  rep : A → Image → Prop
  given : rep a image
  unique : ∀ {ids m n k w i b}, Image.Holds ids n m image w →
    Image.Holds ids k m i w → rep b i → b = a

/-- Present an existing representation at a known image. An unchecked
increment needs an allocated constructor, whereas a checked one can also
accept a tagged word. The representation and its uniqueness are unchanged. -/
def ObjectArgument.atImage {A : Type u} {a : A} (v : ObjectArgument a)
    (image : Image) (h : v.image = image) : ObjectArgument a where
  image := image
  fits := h ▸ v.fits
  rep := v.rep
  given := h ▸ v.given
  unique := by
    subst image
    exact v.unique

/-- Existing encodings induce input representations for all values that fit. -/
def Encoding.argument {A : Type} (e : Encoding A) (a : A) (fits : (e.image a).Fits) : ObjectArgument a where
  image := e.image a
  fits := fits
  rep b i := e.image b = i
  given := rfl
  unique := by
    rintro ids m n k w i b h h' rfl
    exact e.functional _ _ _ _ _ _ _ h' h

/-- Two image lists are observations of the same object at two depths. -/
def SharedSlots (m : Memory.State) (n k : Nat) (xs ys : List Image) : Prop :=
  ∀ (j : Nat) i i', xs[j]? = some i → ys[j]? = some i' →
    ∃ w, Image.Holds dispatcherIds n m i w ∧ Image.Holds dispatcherIds k m i' w

/-- A constructor payload carries the interpretation of all its fields. -/
structure ConstructorFields (A : Type u) where
  value : A
  images : List Image
  rep : A → List Image → Prop
  given : rep value images
  unique : ∀ {m n k ys b}, SharedSlots m n k images ys → rep b ys → b = value

/-- The empty tail does not consume a slot. -/
def ConstructorFields.nil : ConstructorFields Unit where
  value := ()
  images := []
  rep _ xs := xs = []
  given := rfl
  unique := fun _ _ => rfl

/-- Consume slot zero, then shift every remaining observation by one. -/
def ConstructorFields.cons {A : Type u} {B : Type v} {a : A} (head : ObjectArgument a)
    (tail : ConstructorFields B) :
    ConstructorFields (A × B) where
  value := (a, tail.value)
  images := head.image :: tail.images
  rep b ys := ∃ i is, ys = i :: is ∧ head.rep b.1 i ∧ tail.rep b.2 is
  given := ⟨_, _, rfl, head.given, tail.given⟩
  unique := by
    rintro m n k ys b same ⟨i, is, rfl, fst, snd⟩
    obtain ⟨w, l, r⟩ := same 0 _ _ rfl rfl
    exact Prod.ext (head.unique l r fst)
      (tail.unique (m := m) (n := n) (k := k) (fun j => same (j+1)) snd)

/-- A proof field restricts which tuples can be decoded without taking up
space in the object. The observed images still determine the whole subtype. -/
def ConstructorFields.require {A : Type u} (fields : ConstructorFields A)
    (P : A → Prop) (h : P fields.value) : ConstructorFields {x // P x} where
  value := ⟨fields.value, h⟩
  images := fields.images
  rep a := fields.rep a.val
  given := fields.given
  unique := fun shared seen => Subtype.ext (fields.unique shared seen)

/-- Read the actual tag and each of the fields before rebuilding the value. -/
def ConstructorFields.represents {A : Type u} {B : Type v} (fields : ConstructorFields A) (tag : Nat)
    (pack : A → B) (m : Memory.State) (w : Concrete.Value) (b : B) : Prop :=
  ∃ n ys a, Image.Holds dispatcherIds n m (.ctor tag ys) w ∧ fields.rep a ys ∧ pack a = b

/-- All observations of the new object reconstruct precisely the source value. -/
theorem ConstructorFields.exactly {A : Type u} {B : Type v} (fields : ConstructorFields A) (tag : Nat)
    (pack : A → B) (b : B) (agree : pack fields.value = b)
    {m : Memory.State} {w : Concrete.Value} {depth : Nat}
    (held : Image.Holds dispatcherIds depth m (.ctor tag fields.images) w) (y : B) :
    fields.represents tag pack m w y ↔ y = b := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, ys, a, also, rep, rfl⟩
    obtain ⟨_, rfl⟩ := held.pos
    obtain ⟨_, rfl⟩ := also.pos
    rw [fields.unique (Image.Holds.ctor_ctor held also).2 rep, agree]
  · rintro rfl
    exact ⟨_, _, _, held, fields.given, agree⟩

/-- An object that can be laid out as a fresh input tree. -/
abbrev RootImage := {i : Image // i.Fits}

/-- Erased arguments occupy a tagged zero slot at the IR entry. -/
def erasedRoot : RootImage := ⟨.tagged 0, 1, by rw [Image.Buildable]; decide⟩

/-- Keep the proof of representability attached to the image during generation. -/
def ObjectArgument.root {A : Type u} {a : A} (v : ObjectArgument a) : RootImage := ⟨v.image, v.fits⟩

/-- Forget the bounds only after constructing the complete list. -/
def rootImages (xs : List RootImage) : List Image := xs.map Subtype.val

/-- Each root of the call is buildable. -/
theorem rootImages_fit (xs : List RootImage) : ∀ i ∈ rootImages xs, i.Fits := by
  intro i hi
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
  exact x.property

end CertiLean.Source.Claim
