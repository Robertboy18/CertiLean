/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.Image

/-!
# Image read-back across increments, and the retain-and-return body

Facts about `Image.read?`, the read-back of a source value as an `Image` up to a depth:

* `Image.read?_withReferences`: replacing the reference count of an object of the heap does not
  change `Image.read?` at any depth;
* `Image.read?_increment`: so no `Increment` step changes it (persistent, checked tagged and heap
  increments);
* `Image.read?_heap_eq`: it depends on the heap only, not on the locals;
* `Image.read?_field`: a value that reads back as `.ctor tag images` at depth `depth + 1` is the
  address of a constructor object without scalar words or bytes whose field `index` reads back as
  `images[index]` at depth `depth`;
* `Image.increment_exists`: a value that reads back as an image has an `Increment` step when the
  increment is checked, or persistent, or the image is a constructor.

`exec_retained` applies them to the body `inc arg; return arg`: when `arg` holds a value that
represents `b` (`Represent.image encoding`) and the same guard holds for `encoding.image b`, the
body has a run under `model primitives` with no joins that returns a value representing `b` in
`Model.leave caller bodyState`, the caller's locals with the callee's heap.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF CertiLean.Runtime

/-- Replacing an object's reference count preserves every bounded constructor image,
even when the updated object is reachable through several different fields. -/
theorem Image.read?_withReferences {s : State} {address : Nat} {obj : HeapObject}
    (found : s.heap address = some obj) (refs : RefCount) (depth : Nat) :
    Image.read? depth (s.replaceObject address (obj.withReferences refs)) =
      Image.read? depth s := by
  induction depth with
  | zero => funext v; rfl
  | succ n ih =>
    funext v
    cases v with
    | tagged | scalar => rfl
    | heap a =>
      rw [Image.read?.eq_3, Image.read?.eq_3, ih]
      by_cases eq : a = address
      · subst a
        simp only [State.replaceObject, Heap.insert, ↓reduceIte, found]
        obtain ⟨header, payload⟩ := obj
        cases payload <;> try rfl
        case constructor fields words bytes => cases words <;> cases bytes <;> rfl
      · simp [State.replaceObject, Heap.insert, eq]

/-- All increments preserve image readback, including checked tagged values,
unchecked heap references, and increments elided for persistent data. -/
theorem Image.read?_increment {s t : State} {v : Value} {count : Nat} {check persistent : Bool}
    (inc : Increment v count check persistent s t) (depth : Nat) :
    Image.read? depth t = Image.read? depth s := by
  cases inc with
  | persistent | taggedChecked => rfl
  | heap found => exact Image.read?_withReferences found _ depth

/-- Select an object's field using its source image. The returned source value
comes from the actual heap at the same index as the encoded child. -/
theorem Image.read?_field {s : State} {v : Value} {depth tag index : Nat}
    {images : List Image} {child : Image}
    (read : Image.read? (depth + 1) s v = some (.ctor tag images))
    (field : images[index]? = some child) :
    ∃ address header fields result, v = .heap address ∧
      s.heap address = some { header, payload := .constructor fields [] [] } ∧
      fields[index]? = some result ∧ Image.read? depth s result = some child := by
  cases v with
  | tagged | scalar => simp [Image.read?] at read
  | heap a =>
    rw [Image.read?.eq_3] at read
    split at read
    · rename_i header fields found
      obtain ⟨children, all, eq⟩ := Option.map_eq_some_iff.mp read
      cases eq
      obtain ⟨result, member, image⟩ := Image.readAll_getElem? all _ _ field
      exact ⟨a, header, fields, result, rfl, found, member, image⟩
    · contradiction

/-- Changing only the local frame cannot affect any heap image. -/
theorem Image.read?_heap_eq {s t : State} (eq : t.heap = s.heap) (depth : Nat) :
    Image.read? depth t = Image.read? depth s := by
  induction depth with
  | zero => funext v; rfl
  | succ n ih =>
    funext v
    cases v with
    | heap => rw [Image.read?.eq_3, Image.read?.eq_3, eq, ih]
    | tagged | scalar => rfl

variable {B : Type} {encoding : Encoding B} {b : B}
    {entry caller : State} {arg : FVarId} {v : Value}
    {count : Nat} {check persistent : Bool} {primitives : Primitives}

/-- A checked increment accepts tagged inputs. An unchecked increment is justified
by a constructor image, which entails a successful heap lookup. Persistent flags elide it. -/
theorem Image.increment_exists {depth : Nat} {image : Image}
    (read : Image.read? depth entry v = some image)
    (guard : check = true ∨ persistent = true ∨ ∃ tag fields, image = .ctor tag fields)
    (count : Nat) : ∃ t, Increment v count check persistent entry t := by
  cases persistent with
  | true => exact ⟨_, .persistent ..⟩
  | false =>
    cases depth with
    | zero => cases read
    | succ n =>
      cases v with
      | scalar => cases read
      | tagged =>
        cases read
        rcases guard with rfl | h | ⟨_, _, h⟩
        · exact ⟨_, .taggedChecked ..⟩
        · cases h
        · cases h
      | heap a =>
        rw [Image.read?.eq_3] at read
        split at read
        · rename_i header fields found
          exact ⟨_, .heap found⟩
        · contradiction

/-- A source body returning a retained argument terminates and preserves its
encoding when returning to the caller's local frame. -/
theorem exec_retained (argRead : entry.read arg = some v)
    (rep : (Represent.image encoding).holds entry b v)
    (guard : check = true ∨ persistent = true ∨ ∃ tag fields, encoding.image b = .ctor tag fields) :
    ∃ result bodyState,
      Exec (model primitives) .empty entry (.inc arg count check persistent (.return arg))
        (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave caller bodyState) b result := by
  obtain ⟨depth, read⟩ := rep
  obtain ⟨t, step⟩ := Image.increment_exists read guard count
  have last := (Increment.preserves_read _ _ _ _ _ _ step arg).trans argRead
  refine ⟨v, t, .increment argRead step (.return last), depth, ?_⟩
  rw [Image.read?_heap_eq (s := t) (t := Model.leave caller t) rfl, Image.read?_increment step, read]

end CertiLean.Source.Claim
