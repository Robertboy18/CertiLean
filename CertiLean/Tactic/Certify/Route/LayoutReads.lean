/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.BoxPath

/-! # From complete constructor layouts to the observations of a test

A caller may know the full physical layout of each constructor it
supplies. This gives the smaller set of observations in the execution
proof, including for a switch that never reads the payload of a branch.
No condition on that unused payload is added to the execution proof.
-/

@[expose] public section
namespace CertiLean.EndToEnd.ProjectTest
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime (Heap)

/-- An allocated constructor with its exact tag and field counts. -/
def HasPayload (heap : Heap) (info : CtorInfo) (v : SourceValue)
    (fields : List SourceValue) (words : List UInt64) (bytes : List UInt8) : Prop :=
  ∃ a obj, v = .heap a ∧ heap a = some obj ∧ obj.header.tag = info.cidx ∧
    obj.payload = .constructor fields words bytes ∧
    fields.length = info.size ∧ words.length = info.usize ∧ bytes.length = info.ssize

/-- Every inspected sibling has its own full layout or its actual byte,
all in the fields of the very same parent. -/
def Sibling.Present (heap : Heap) (fields : List SourceValue) (bytes : List UInt8) :
    Sibling → Prop
  | .tag slot child =>
    ∃ w, fields[slot]? = some w ∧
      ((child.size + child.usize + child.ssize = 0 ∧ w = .tagged child.cidx) ∨
        ∃ fs ws bs, HasPayload heap child w fs ws bs)
  | .byte off b => bytes[off]? = some b

private theorem Sibling.Present.read {heap info v fields words bytes step}
    (present : Present heap fields bytes step)
    (obj : HasPayload heap info v fields words bytes) :
    Sibling.reads heap info v step = true := by
  obtain ⟨a, o, rfl, get, _, data, objects, sizes, _⟩ := obj
  cases step with
  | tag slot child =>
    obtain ⟨w, field, full⟩ := present
    have tag : TagImage.tag? heap w = some child.cidx := by
      rcases full with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl, atChild, header, _⟩
      · rfl
      · simp [TagImage.tag?, atChild, header]
    simp [Sibling.reads, TagImage.field?, get, data, field, tag]
  | byte off b =>
    change bytes[off]? = some b at present
    simp [Sibling.reads, byte?, guard, get, data, objects, sizes, present]

/-- A fully laid out path. Constructors without fields can be tagged
immediates. Object projections follow actual slots, and scalar loads
require the exact byte at the selected offset. -/
inductive Complete (heap : Heap) : Path → SourceValue → Prop where
  | immediate {info : CtorInfo} (empty : info.size + info.usize + info.ssize = 0) :
      Complete heap (.last info) (.tagged info.cidx)
  | allocated {info v fields words bytes} (obj : HasPayload heap info v fields words bytes) :
      Complete heap (.last info) v
  | project {info v fields words bytes slot w child tested}
      (obj : HasPayload heap info v fields words bytes) (field : fields[slot]? = some w)
      (nested : Complete heap child w) : Complete heap (.project tested info slot child) v
  | boxed (b : UInt8) : Complete heap (.byte b) (.tagged b.toNat)
  | stored {info v fields words bytes off b tested} (obj : HasPayload heap info v fields words bytes)
      (byte : bytes[off]? = some b) : Complete heap (.stored tested info off b) v
  | siblings {info v fields words bytes steps tested}
      (obj : HasPayload heap info v fields words bytes)
      (present : ∀ step ∈ steps, Sibling.Present heap fields bytes step) :
      Complete heap (.siblings tested info steps) v

/-- Full constructor layouts suffice whether or not a given tag is tested. -/
theorem Complete.reads {heap path v} (h : Complete heap path v) :
    ProjectTest.reads heap path v = true := by
  induction h with
  | immediate => simp [ProjectTest.reads, TagImage.reads, TagImage.tag?]
  | allocated obj =>
    obtain ⟨a, o, rfl, get, tag, _⟩ := obj
    simp [ProjectTest.reads, TagImage.reads, TagImage.tag?, get, tag]
  | project obj field nested ih =>
    obtain ⟨a, o, rfl, get, tag, data, _⟩ := obj
    simp [ProjectTest.reads, TagImage.field?, TagImage.tag?, get, tag, data, field, ih]
  | boxed => simp [ProjectTest.reads]
  | stored obj byte =>
    obtain ⟨a, o, rfl, get, tag, data, objects, sizes, _⟩ := obj
    simp [ProjectTest.reads, TagImage.tag?, byte?, guard, get, tag, data, objects, sizes, byte]
  | siblings obj present =>
    simp only [ProjectTest.reads, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, fun step mem => (present step mem).read obj⟩
    obtain ⟨a, o, rfl, get, tag, _⟩ := obj
    simp [TagImage.tag?, get, tag]

/-- Tag-only paths test the constructor at every step. -/
def fromTags : TagImage.Path → Path
  | .last info => .last info
  | .child info slot child => .project true info slot (fromTags child)

private theorem reads_fromTags (heap : Heap) (path : TagImage.Path) :
    reads heap (fromTags path) = TagImage.reads heap path := by
  induction path with
  | last => rfl
  | child _ _ _ ih =>
    funext v
    simp [fromTags, reads, TagImage.reads, ih]

/-- A complete tag path is represented by the covered-image route too. -/
theorem Complete.tagReads {heap path v} (h : Complete heap (fromTags path) v) :
    TagImage.reads heap path v = true := by
  rw [← reads_fromTags]
  exact h.reads

end CertiLean.EndToEnd.ProjectTest
