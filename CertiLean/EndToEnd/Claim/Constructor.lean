/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.RetainedRoute
public import CertiLean.EndToEnd.Claim.Retained.Body
import all CertiLean.EndToEnd.Claim.Retained.Layout
import all CertiLean.EndToEnd.Claim.Retained.Binding
import all CertiLean.EndToEnd.Claim.Retained.Body

/-! # Read back a fresh constructor from an arbitrary forest of arguments -/

@[expose] public section
namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF CertiLean.Runtime
attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- Evaluate argument slots symbolically. A caller may also provide a
representation of the erased runtime argument. -/
def operandValuesWith {α : Type} (erased : Option α)
    (ps : List (Param .impure)) (values : List α) :
    List (Arg .impure) → Option (List α)
  | [] => some []
  | .erased :: xs => do
    return (← erased) :: (← operandValuesWith erased ps values xs)
  | .fvar x :: xs => do
    let index ← parameterSlot x ps
    let field ← values[index]?
    return field :: (← operandValuesWith erased ps values xs)
  | _ => none

/-- Constructor fields are selected only from actual parameter slots. -/
def operandValues {α : Type} := @operandValuesWith α none

/-- A successful symbolic argument selection realizes the corresponding action
on the bound values and preserves any relation on individual slots. -/
private theorem operands_read {α : Type} {p : Primitives}
    {ps : List (Param .impure)} {values : List α} {args : List Value} {s entry : State}
    {xs : List (Arg .impure)} {passed : List α} {R : α → Value → Prop}
    (bound : bindParams (model p) ps args s = some entry)
    {cur : State} (locals : ∀ x, entry.read x = cur.read x)
    (rel : ∀ (j : Nat) a, values[j]? = some a → ∃ v, args[j]? = some v ∧ R a v)
    {erased : Option α} (rep : ∀ a, erased = some a → R a Value.erased)
    (selection : operandValuesWith erased ps values xs = some passed) :
    ∃ vs : List Value, EvalArgs (model p) cur xs vs ∧ vs.length = passed.length ∧
      ∀ (j : Nat) a, passed[j]? = some a → ∃ v, vs[j]? = some v ∧ R a v := by
  induction xs generalizing passed with
  | nil =>
    cases selection
    exact ⟨[], .nil, rfl, by simp⟩
  | cons x xs ih =>
    cases x with
    | type _ h => cases h
    | erased =>
      obtain ⟨a, hit, tail⟩ := Option.bind_eq_some_iff.mp selection
      obtain ⟨rest, take, eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      obtain ⟨vs, steps, len, reads⟩ := ih take
      refine ⟨Value.erased :: vs, .cons .erased steps, congrArg Nat.succ len, ?_⟩
      rintro (_ | j) b hb
      · cases hb; exact ⟨_, rfl, rep _ hit⟩
      · exact reads j b hb
    | fvar x =>
      simp only [operandValuesWith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at selection
      obtain ⟨idx, slot, a, selected, tail, rest, rfl⟩ := selection
      obtain ⟨v, found, related⟩ := rel idx a selected
      obtain ⟨vs, steps, len, reads⟩ := ih rest
      obtain ⟨_, read⟩ := binding bound x
      rw [slot, locals] at read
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
    {cur : State} (locals : ∀ x, entry.read x = cur.read x)
    {xs : List (Arg .impure)} {fields : List Image}
    (found : operandValues params images xs = some fields) :
    ∃ vs : List Value, EvalArgs (model primitives) cur xs vs ∧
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
    bound locals related (erased := none) (by simp) found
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

/-- A retain also preserves readback *after* the same allocation on both
sides. This covers aliases and does not need a global heap well-formedness
hypothesis. If the new address already existed, allocation overwrites it. -/
private theorem read_after_alloc {s t : State} {v : Value} {n : Nat} {check persistent : Bool}
    (inc : Increment v n check persistent s t) (object : HeapObject) (depth : Nat) :
    Image.read? depth (t.allocate object).1 = Image.read? depth (s.allocate object).1 := by
  cases inc with
  | taggedChecked | persistent => rfl
  | heap found =>
    rename_i old a
    by_cases same : a = s.next
    · apply Image.read?_heap_eq
      funext k
      by_cases h : k = s.next <;> simp [State.allocate, State.replaceObject, Heap.insert, same, h]
    · have keep : (s.allocate object).1.heap a = some old := by
        simpa [State.allocate, Heap.insert, same] using found
      rw [← Image.read?_withReferences keep (old.header.references.increment n) depth]
      apply Image.read?_heap_eq
      funext k
      by_cases h : k = a
      · simp [State.allocate, State.replaceObject, Heap.insert, h, same]
      · simp [State.allocate, State.replaceObject, Heap.insert, h]

/-- A nullary constructor becomes an immediate tag. Accept a numeral only
when the caller also supplies the literal semantics. -/
def constructorImmediate? (literals : Bool) : LetValue .impure → Option Nat
  | .ctor c xs _ => if c.isScalar && xs.isEmpty then some c.cidx else none
  | .lit (.nat n) => if literals then some n else none
  | _ => none

/-- A local immediate can be treated as the last parameter of the frame.
This respects the same shadowing rule as a normal parameter binding. -/
def constructorParam (d : LetDecl .impure) : Param .impure :=
  ⟨d.fvarId, d.binderName, d.type, false⟩

/-- Check all retains and tagged locals, and the final all-object allocation
and return. An unchecked retain needs a heap operand. -/
def constructorResult? (literals : Bool) (params : List (Param .impure))
    (images : List Image) : Code .impure → Option Image
  | .inc x _ check persistent next => do
    let i ← images[← parameterSlot x params]?
    let _ ← retain? check persistent i
    constructorResult? literals params images next
  | .let d next => do
    if let some n := constructorImmediate? literals d.value then
      if n < smallNatBound RuntimeLimits.lean64 then
        constructorResult? literals (params ++ [constructorParam d]) (images ++ [.tagged n]) next
      else none
    else
      let .return x := next | none
      let .ctor c xs _ := d.value | none
      if x.name = d.fvarId.name then
        if !c.isScalar && c.usize == 0 && c.ssize == 0 then
          return .ctor c.cidx (← operandValues params images xs.toList)
        else none
      else none
  | _ => none

/-- The fragment independent of the choice of literal semantics. -/
def constructed? := constructorResult? false

/-- An immediate following any parameter list is written last. -/
private theorem bind_last {p : Primitives} {params : List (Param .impure)}
    {args : List Value} {s t : State}
    (bound : bindParams (model p) params args s = some t) (d : LetDecl .impure) (v : Value) :
    bindParams (model p) (params ++ [constructorParam d]) (args ++ [v]) s =
      some (t.write d.fvarId v) := by
  induction params generalizing args s with
  | nil => cases args <;> cases bound; rfl
  | cons a as ih =>
    cases args with
    | nil => contradiction
    | cons x xs => exact ih (s := s.write a.fvarId x) (args := xs) bound

/-- Appending a tagged word to a layout neither allocates nor changes old addresses. -/
private theorem layout_last (n : Nat) (s : State) (xs : List ArgumentTree) :
    ArgumentTree.layoutAll s (xs ++ [.tagged n]) =
      let result := ArgumentTree.layoutAll s xs
      (result.1, result.2 ++ [.tagged n]) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ArgumentTree.layoutAll, ih]

/-- The pure constructor case does not inspect the literal interpreter. -/
private theorem immediate_step {p : Primitives} {literals : Bool} {v : LetValue .impure}
    {n : Nat} (literal : literals = true → p.literal = LiteralEvaluation RuntimeLimits.lean64)
    (found : constructorImmediate? literals v = some n) (small : n < smallNatBound RuntimeLimits.lean64)
    (s : State) (ty : Expr) : EvalLet (model p) s ty v s (.tagged n) := by
  unfold constructorImmediate? at found
  split at found
  · rename_i c xs _
    split at found <;> try contradiction
    rename_i test
    obtain ⟨scalar, empty⟩ := Bool.and_eq_true_iff.mp test
    have : xs = #[] := Array.isEmpty_iff.mp empty
    subst xs
    cases found
    refine .constructor .nil ?_
    change ConstructorAllocation c [] s s (.tagged c.cidx)
    simp [ConstructorAllocation, scalar]
  · split at found <;> try contradiction
    rename_i ready
    cases found
    refine .literal ?_
    change p.literal _ _ _ _
    rw [literal ready]
    exact .natImmediate small
  · contradiction

/-- Allocate the result and decode its fields in the final heap. Neither
the source of the field words nor the sequence of retains matters here. -/
private theorem return_fields {primitives : Primitives} {state cur : State}
    {B : Type} {encoding : Encoding B} {b : B} {d : LetDecl .impure}
    {c : CtorInfo} {xs : Array (Arg .impure)} {vs : List Value} {fields : List Image}
    (rhs : d.value = .ctor c xs) (ns : c.isScalar = false) (u : c.usize = 0) (s : c.ssize = 0)
    (computed : Image.ctor c.cidx fields = encoding.image b)
    (eval : EvalArgs (model primitives) cur xs.toList vs) (depth : Nat)
    (read : Image.readAll (Image.read? depth
        (cur.allocate (HeapObject.initialConstructor c vs)).1) vs = some fields) :
    ∃ result bodyState, Exec (model primitives) .empty cur (.let d (.return d.fvarId))
        (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  let alloc := cur.allocateConstructor c vs
  have step : EvalLet (model primitives) cur d.type d.value alloc.1 alloc.2 := by
    rw [rhs]
    refine .constructor eval ?_
    change ConstructorAllocation c vs cur alloc.1 alloc.2
    simp [ConstructorAllocation, ns, alloc]
  refine ⟨alloc.2, alloc.1.write d.fvarId alloc.2,
    .letStep step (.return (Model.read_write_same ..)), depth + 1, ?_⟩
  rw [Image.read?_heap_eq (s := alloc.1)
    (t := Model.leave state (alloc.1.write d.fvarId alloc.2)) rfl]
  change Image.read? (depth + 1) (cur.allocateConstructor c vs).1 (.heap cur.next) =
    some (encoding.image b)
  rw [Image.read?.eq_3, State.allocateConstructor_lookup cur c vs, ← computed]
  simp only [HeapObject.initialConstructor, u, s, List.replicate_zero]
  unfold State.allocateConstructor
  rw [read]
  rfl

/-- Execute the checked prefix and allocation. The argument layout stays
fixed across retains. A tagged local extends the layout without allocation.
The readback equations hold both now and after the final fresh allocation. -/
private theorem exec_from {program : CompCert.V318.Concrete.CheckedProgram}
    {primitives : Primitives} {params : List (Param .impure)}
    {state entry : State} {args : List Value} {images : List Image} {depth : Nat}
    {B : Type} {encoding : Encoding B} {b : B} {code : Code .impure}
    {literals : Bool}
    (literal : literals = true → primitives.literal = LiteralEvaluation RuntimeLimits.lean64)
    (positive : depth ≠ 0) (fit : ∀ child ∈ images, child.Buildable depth)
    (computed : constructorResult? literals params images code = some (encoding.image b))
    (layout : EndToEnd.InitialLayout program (images.map Image.tree) state args)
    (bound : bindParams (model primitives) params args (Model.enter state) = some entry)
    (cur : State) (locals : ∀ x, entry.read x = cur.read x)
    (reads : Image.read? depth cur = Image.read? depth entry)
    (fresh : ∀ o, Image.read? depth (cur.allocate o).1 = Image.read? depth (entry.allocate o).1) :
    ∃ result bodyState, Exec (model primitives) .empty cur code (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  cases code with
  | inc x count check persistent next =>
    unfold constructorResult? at computed
    obtain ⟨k, slot, h⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨i, selected, step⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j, test, rest⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨rfl, guard⟩ := retain_ok test
    obtain ⟨v, read, image⟩ := Image.read_bound fit slot selected layout bound
    rw [locals] at read
    rw [← reads] at image
    obtain ⟨t, inc⟩ := Image.increment_exists image guard count
    obtain ⟨r, u, run, held⟩ := exec_from literal positive fit rest layout bound t
      (fun y => (locals y).trans (Increment.preserves_read _ _ _ _ _ _ inc y).symm)
      ((Image.read?_increment inc depth).trans reads)
      (fun o => (read_after_alloc inc o depth).trans (fresh o))
    exact ⟨r, u, .increment read inc run, held⟩
  | «let» d next =>
    unfold constructorResult? at computed
    split at computed
    · rename_i n found
      split at computed <;> try contradiction
      rename_i small
      let v := Value.tagged n
      have fits : ∀ i ∈ images ++ [Image.tagged n], i.Buildable depth := by
        intro i hi
        rcases List.mem_append.mp hi with old | extra
        · exact fit i old
        · obtain rfl := List.mem_singleton.mp extra
          cases depth with
          | zero => contradiction
          | succ => exact small
      have laid : EndToEnd.InitialLayout program ((images ++ [Image.tagged n]).map Image.tree)
          state (args ++ [v]) := by
        obtain ⟨m, a, alloc, objects, initial, world, placed⟩ := layout
        refine ⟨m, a, alloc, objects, initial, world, ?_⟩
        simp only [List.map_append, List.map_cons, List.map_nil, Image.tree]
        rw [layout_last, placed]
      obtain ⟨r, s, run, held⟩ := exec_from literal positive fits computed laid
        (bind_last bound d v) (cur.write d.fvarId v)
        (by intro y; rw [State.read_write, State.read_write, locals])
        (by rw [Image.read?_heap_eq (s := cur) (t := cur.write d.fvarId v) rfl,
              Image.read?_heap_eq (s := entry) (t := entry.write d.fvarId v) rfl, reads])
        (by
          intro o
          rw [Image.read?_heap_eq (s := (cur.allocate o).1)
                (t := ((cur.write d.fvarId v).allocate o).1) rfl,
              Image.read?_heap_eq (s := (entry.allocate o).1)
                (t := ((entry.write d.fvarId v).allocate o).1) rfl, fresh])
      exact ⟨r, s, .letStep (immediate_step literal found small cur d.type) run, held⟩
    · split at computed <;> try contradiction
      rename_i x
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
      obtain ⟨vs, eval, read⟩ := fields_read fit layout bound locals h
      refine return_fields rhs ns u s computed eval depth ?_
      rw [fresh]
      exact read _ (keeps_allocate entry _)
  | _ => contradiction
termination_by structural code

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
  exact exec_from (literals := false) (by simp) (depth := depth+1) (by omega)
    (fun i hi => (fit i hi).mono (by omega)) computed layout bound entry
    (fun _ => rfl) rfl (fun _ => rfl)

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

/-- Small numerals and nullary constructor tags use the same immediate
readback. The packer checks the constructor and its index separately. -/
def ObjectArgument.immediate (n : Nat) (small : n < smallNatBound RuntimeLimits.lean64) :
    ObjectArgument n :=
  Encoding.nat.argument n ⟨1, by change Image.Buildable 1 (.tagged n); exact small⟩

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

/-- The pointer load reads the same machine word for every choice of the
header identifiers. Constructor readback can therefore be transported
to the dispatcher used by the existing field decoder. -/
theorem Image.Holds.withIdentifiers {ids n m i w} (held : Image.Holds ids n m i w)
    (other : EmitC.ProjectionHeaderClight.Identifiers) : Image.Holds other n m i w := by
  induction n generalizing i w with
  | zero => cases held
  | succ n ih =>
    cases i with
    | tagged => exact held
    | ctor tag fields =>
      obtain ⟨b, rfl, live, small, read, slots⟩ := held
      refine ⟨b, rfl, live, small, read, ?_⟩
      intro j i found
      obtain ⟨v, load, field⟩ := slots j i found
      exact ⟨v, load, ih field⟩

/-- Regard a newly constructed value as a field of another constructor.
The field decoder is used at the actual final memory and depth, even
when another result shares one of the fields. -/
def ConstructorFields.argument {A : Type u} {B : Type v}
    (fields : ConstructorFields A) (roots : List RootImage)
    (layout : fields.images = rootImages roots)
    (tag : Nat) (ready : CtorReady RuntimeLimits.lean64 (Image.treeInfo tag fields.images.length))
    (pack : A → B) : ObjectArgument (pack fields.value) where
  image := .ctor tag fields.images
  fits := .ctor ready (by rw [layout]; exact rootImages_fit roots)
  rep b i := ∃ ys a, i = .ctor tag ys ∧ fields.rep a ys ∧ pack a = b
  given := ⟨_, _, rfl, fields.given, rfl⟩
  unique := by
    rintro ids m n k w i b held also ⟨ys, a, rfl, rep, rfl⟩
    obtain ⟨_, rfl⟩ := held.pos
    obtain ⟨_, rfl⟩ := also.pos
    have shared := (Image.Holds.ctor_ctor (held.withIdentifiers dispatcherIds)
      (also.withIdentifiers dispatcherIds)).2
    exact congrArg pack (fields.unique shared rep)

/-- A constructor with no stored fields is returned as a tag. The
packer still checks any erased fields, including source proofs. -/
def ConstructorFields.nullary {A : Type u} {B : Type v} (fields : ConstructorFields A)
    (empty : fields.images = []) (tag : Nat) (small : tag < smallNatBound RuntimeLimits.lean64)
    (pack : A → B) : ObjectArgument (pack fields.value) where
  image := .tagged tag
  fits := (ObjectArgument.immediate tag small).fits
  rep b i := i = .tagged tag ∧ ∃ a, fields.rep a [] ∧ pack a = b
  given := ⟨rfl, _, empty ▸ fields.given, rfl⟩
  unique := by
    rintro ids m n k w i b _ _ ⟨_, a, rep, rfl⟩
    apply congrArg pack
    apply fields.unique (m := m) (n := n) (k := k) _ rep
    intro j x y _ found
    simp at found

end CertiLean.Source.Claim
