/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Fresh.Foreign

/-!
# Retaining fields of an argument to a foreign call

A returned tree may contain pointers to existing objects several levels
inside an owned parameter. The source and C selectors use the same field
paths. The usual allocation proof can then treat the selected words as
the arguments of the tree.
-/

@[expose] public section

namespace CertiLean.Source.Model.Nested

open CertiLean.Runtime

/-- A child of a constructor or an object array. -/
inductive Field where
  | ctor (index : Nat)
  | array (index : Nat)
  deriving DecidableEq

/-- A path denotes the existing object itself, preserving aliases. -/
inductive Project (s : State) : Value → List Field → Value → Prop
  | here {v} : Project s v [] v
  | ctor {a o fields words bytes i v path r} (found : s.heap a = some o)
      (layout : o.payload = .constructor fields words bytes)
      (field : fields[i]? = some v) (child : Project s v path r) :
      Project s (.heap a) (.ctor i :: path) r
  | array {a o n c fields i v path r} (found : s.heap a = some o)
      (layout : o.payload = .array n c fields)
      (slot : fields[i]? = some v) (child : Project s v path r) :
      Project s (.heap a) (.array i :: path) r

/-- Read only the requested paths, in order, before releasing the owner. -/
def Select (s : State) (root : Value) (paths : List (List Field)) (vs : List Value) : Prop :=
  List.Forall₂ (Project s root) paths vs ∧ allObjectValues vs

end CertiLean.Source.Model.Nested

namespace CertiLean.CompCert.V318.Concrete.Runtime.Nested

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall Shape)
open CertiLean.Source.Model.Nested
open CertiLean.Tactic.Certify.ArrayCall (ArrayTieAt)
open CertiLean.Source.Claim (arrayDataOffset)

/-- The two data offsets of lean.h on LP64. -/
def offset : Field → Int
  | .ctor i => Int.ofNat (8 + 8 * i)
  | .array i => ((arrayDataOffset + 8 * i : Nat) : Int)

/-- Follow the exact words in the C blocks. -/
def project (m : Memory.State) (root : Value) : List Field → Option Value
  | [] => some root
  | field :: path =>
      match root with
      | .pointer b ofs => if ofs = Offset.zero then
          (m.load .int64 b (offset field)).bind fun v => project m v path
        else none
      | _ => none

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {w : BlockAllocation}
  {s : CertiLean.Runtime.State} {m : Memory.State}
  {root : SourceValue} {word : Value}

/-- Every successful source traversal has the corresponding C pointer,
including traversals alternating between arrays and constructors. -/
theorem load (rel : AllocationStateRelation ids reserved w s m)
    (arrays : @ArrayTieAt .constant (fun _ => .uncounted) w s m)
    {path result} (found : Project s root path result) (related : w.ValueRelation root word) :
    ∃ v, project m word path = some v ∧ w.ValueRelation result v := by
  induction found generalizing word with
  | here => exact ⟨_, rfl, related⟩
  | ctor lookup layout field _ ih =>
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    obtain ⟨v, holds, reads⟩ := rel.objectFieldLoad lookup layout field
    obtain ⟨r, path, kept⟩ := ih (word := v)
      ⟨holds, (rel.constructors _ _ _ _ _ lookup layout).objectFieldsAllocated _ _ field⟩
    exact ⟨r, by simpa only [project, offset, ite_true, reads, Option.bind_some] using path, kept⟩
  | @array a o n c fields i v path r lookup layout slot _ ih =>
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    obtain ⟨ws, ⟨_, sized, slots, _⟩, values⟩ := arrays _ _ _ _ _ lookup layout
    have valid := rel.sourceWellFormed.validObjects _ _ lookup
    rw [CertiLean.Runtime.HeapObject.Valid, layout] at valid
    obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp slot
    have aligned : i < ws.length := by rwa [sized, ← valid.2.2.2.2.1]
    obtain ⟨u, tail, kept⟩ := ih (values i bound aligned)
    exact ⟨u, by simpa only [project, offset, ite_true, slots i aligned, Option.bind_some] using tail, kept⟩

/-- All selected aliases are related in the unchanged world. -/
theorem select (rel : AllocationStateRelation ids reserved w s m)
    (arrays : @ArrayTieAt .constant (fun _ => .uncounted) w s m)
    {paths values} (found : List.Forall₂ (Project s root) paths values)
    (related : w.ValueRelation root word) :
    ∃ ws, paths.mapM (project m word) = some ws ∧ w.ArgumentsRelation values ws := by
  induction found with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons first _ ih =>
    obtain ⟨v, hit, one⟩ := load rel arrays first related
    obtain ⟨vs, hits, more⟩ := ih
    exact ⟨v :: vs, by simp [List.mapM_cons, hit, hits], .cons one more⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Nested
