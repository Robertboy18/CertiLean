/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.Spine

/-! # Constructor field paths in a heap of closures and constructors

Only projections extend a path. In particular, the result of calling an
arbitrary argument closure is never assumed to have this property. -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.Runtime

/-- An object reachable from a value by reading zero or more constructor fields. -/
inductive FieldPath (s : State) (v : CertiLean.Runtime.Value) : Address → Prop where
  | root {a} (eq : v = .heap a) : FieldPath s v a
  | field {a b o vs us bs} (path : FieldPath s v a) (found : s.heap a = some o)
      (ctor : o.payload = .constructor vs us bs) (member : CertiLean.Runtime.Value.heap b ∈ vs) :
      FieldPath s v b

/-- A path starting at a root of a release worklist is reached by the worklist. -/
theorem FieldPath.reaches {s : State} {v : CertiLean.Runtime.Value} {a : Address}
    {roots : List CertiLean.Runtime.Value} (path : FieldPath s v a)
    (single : s.SingleOrStuckHeap)
    (root : ∀ b, v = .heap b → Reaches s roots b) : Reaches s roots a := by
  induction path with
  | root eq => exact root _ eq
  | field _ found ctor member ih => exact .field ih found (single _ _ found) ctor member

/-- Every block along the paths supports either the constructor or the closure relation. -/
def FieldBlocks (s : State) (v : CertiLean.Runtime.Value) : Prop :=
  ∀ a, FieldPath s v a → ∃ o, s.heap a = some o ∧
    ((∃ vs us bs, o.payload = .constructor vs us bs) ∨
     (∃ f n vs, o.payload = .closure f n vs))

/-- A projection from the root takes a suffix of the paths. -/
theorem FieldBlocks.projection {i : Nat} {s t : State} {v w : CertiLean.Runtime.Value}
    (held : FieldBlocks s v) (step : ObjectProjection i v s t w) : FieldBlocks s w := by
  cases step with
  | constructor lookup payload field =>
    intro a path
    apply held
    induction path with
    | root eq =>
      rw [eq] at field
      exact .field (.root rfl) lookup payload (List.mem_of_getElem? field)
    | field _ found ctor member ih => exact .field ih found ctor member

/-- Preserving the payloads of the original paths suffices. No condition is
needed on the rest of the heap, including newly allocated blocks. -/
theorem FieldBlocks.move {s t : State} {v : CertiLean.Runtime.Value} (held : FieldBlocks s v)
    (kept : ∀ a o, FieldPath s v a → s.heap a = some o →
      ∃ p, t.heap a = some p ∧ p.payload = o.payload) : FieldBlocks t v := by
  have old : ∀ a, FieldPath t v a → FieldPath s v a := by
    intro a path
    induction path with
    | root eq => exact .root eq
    | field _ found ctor member ih =>
      obtain ⟨o, lookup, _⟩ := held _ ih
      obtain ⟨_, same, eq⟩ := kept _ _ ih lookup
      cases Option.some.inj (same.symm.trans found)
      exact .field ih lookup (eq.symm.trans ctor) member
  intro a path
  obtain ⟨o, lookup, kind⟩ := held _ (old a path)
  obtain ⟨p, found, eq⟩ := kept a o (old a path) lookup
  exact ⟨p, found, by rw [eq]; exact kind⟩

/-- Strong constructor spines remain available. With checked switches only
the blocks along the field paths matter. -/
def PathValue (checked : Bool) (indices : List Nat) (s : State) (v : CertiLean.Runtime.Value) : Prop :=
  if checked then FieldBlocks s v else SpineConstructors indices s v

namespace PathValue

variable {checked : Bool} {indices : List Nat} {s t : State} {v : CertiLean.Runtime.Value}

/-- The tracked value is preserved when all payloads are preserved. -/
theorem of_payloads (held : PathValue checked indices s v)
    (kept : ∀ a o, s.heap a = some o → ∃ p, t.heap a = some p ∧ p.payload = o.payload) :
    PathValue checked indices t v := by
  cases checked
  · exact SpineConstructors.of_payloads kept held
  · exact FieldBlocks.move held fun a o _ => kept a o

/-- Changing locals does not change the tracked field paths. -/
theorem of_heap_eq (held : PathValue checked indices s v) (eq : t.heap = s.heap) :
    PathValue checked indices t v :=
  held.of_payloads fun _ o lookup => ⟨o, by rw [eq]; exact lookup, rfl⟩

/-- Apply the worklist frame property to the tracked paths. -/
theorem of_reached {roots : List CertiLean.Runtime.Value}
    (held : PathValue checked indices s v) (single : s.SingleOrStuckHeap)
    (kept : ∀ a o, Reaches s roots a → s.heap a = some o →
      ∃ p, t.heap a = some p ∧ p.payload = o.payload)
    (root : ∀ a, v = .heap a → Reaches s roots a) : PathValue checked indices t v := by
  cases checked
  · exact SpineConstructors.of_reached single kept held root
  · exact FieldBlocks.move held fun a o path => kept a o (path.reaches single root)

/-- Every tracked projection takes a tracked value. -/
theorem projection {index : Nat} {w : CertiLean.Runtime.Value}
    (held : PathValue checked indices s v) (member : index ∈ indices)
    (step : ObjectProjection index v s t w) : PathValue checked indices s w := by
  cases checked
  · exact SpineConstructors.projection held member step
  · exact FieldBlocks.projection held step

/-- An increment only changes a reference count. -/
theorem increment {indices : List Nat} {value tag : CertiLean.Runtime.Value}
    {count : Nat} {check : Bool} {state later : CertiLean.Runtime.State}
    (step : CertiLean.Runtime.Increment value count check false state later)
    (spine : PathValue checked indices state tag) : PathValue checked indices later tag :=
  spine.of_payloads step.samePayloads

end PathValue

end CertiLean.CompCert.V318.Concrete.Runtime
