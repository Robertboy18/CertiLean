/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Claim.ImageList
public import CertiLean.Simulation.Concrete.Body.Once.Mark

/-!
# Images under the count words

The count `m_rc` of an object is the 32-bit word at byte 0 of its block. An image
(`Image.Holds`) reads the packed header word at byte 4 and the object fields from byte 8 on, so
a store at a count word keeps every image whose constructors have fewer than 256 object fields
(the bound of the 8-bit `m_other`, under which `constructorObjectFieldOffset_intOfNat` gives the
field offset `8 + 8 * index` exactly, so it never meets the 4 bytes of the count). The walk of
`lean_mark_persistent` (`MarkPersistentMemoryRun`, `Simulation/Concrete/Body/Once/Mark.lean`)
stores only 0 at count words, so it keeps these images too:

* `Image.FieldsFit n i`: every constructor of `i`, down to the depth `n` of `Image.Holds`, has
  fewer than 256 object fields; `Encoding.listImage_fieldsFit`: the image of every list whose
  element images fit;
* `Image.Holds.store_count` (every image that fits, every count store) and
  `Image.Holds.markPersistentMemoryRun` (every image that fits, every run of the walk, from every
  worklist);
* `MemRep.image_holds_store_count` and `MemRep.image_holds_markPersistentMemoryRun`: the same for
  every value held by `MemRep.image E` whose images fit at every depth.

Proof scope: none by itself; frame facts of an output representation of total correctness.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- Every constructor of the image `i`, down to the depth `n` of `Image.Holds`, has fewer than
256 object fields (the 8-bit `m_other` of its header). -/
def Image.FieldsFit : Nat → Image → Prop
  | 0, _ => True
  | _ + 1, .tagged _ => True
  | n + 1, .ctor _ fields => fields.length < 256 ∧ ∀ image ∈ fields, FieldsFit n image

/-- **The frame of an image under a count store.** A 32-bit store at byte 0 of any block keeps
every image whose constructors have fewer than 256 object fields: the header word at byte 4 and
the object fields at `8 + 8 * index` lie past the count word. -/
theorem Image.Holds.store_count {projectionIds : ProjectionHeaderClight.Identifiers}
    {memory later : Memory.State} {block : Block} {value : Concrete.Value}
    (store : memory.store .int32 block 0 value = some later) :
    ∀ (n : Nat) (i : Image) (v : Concrete.Value), i.FieldsFit n →
      Holds projectionIds n memory i v → Holds projectionIds n later i v
  | 0, _, _, _, holds => holds.elim
  | _ + 1, .tagged _, _, _, holds => holds
  | n + 1, .ctor _ fields, _, ⟨count, fit⟩, ⟨b, rfl, valid, fits, tagRead, fieldsRead⟩ => by
    refine ⟨b, rfl, ?_, fits, ?_, fun index image member => ?_⟩
    · rw [Memory.State.validBlock, Memory.State.nextBlock_store store]
      exact valid
    · have far : 4 ≤ (Layout.packedHeaderOffset).toNat := by decide
      unfold Memory.dereference at tagRead ⊢
      rw [dereferenceLocation_store_int32_zero store (Or.inr far)]
      exact tagRead
    · obtain ⟨fieldValue, read, holds⟩ := fieldsRead index image member
      have indexFit : index < 256 := by
        have inside := (List.getElem?_eq_some_iff.mp member).1
        omega
      have offsetEq := Int.ofNat.inj (constructorObjectFieldOffset_intOfNat index indexFit)
      have far : 4 ≤ (Layout.constructorObjectFieldOffset index).toNat := by
        omega
      refine ⟨fieldValue, ?_,
        store_count store n image fieldValue (fit image (List.mem_of_getElem? member)) holds⟩
      unfold Memory.dereference at read ⊢
      rw [dereferenceLocation_store_int32_zero store (Or.inr far)]
      exact read

/-- **The frame of an image under `lean_mark_persistent`.** Every run of the walk of
`lean_mark_persistent`, from every worklist, keeps every image whose constructors have fewer than
256 object fields: a step pops a scalar or a persistent object without a write, or stores 0 at the
count word of a block. -/
theorem Image.Holds.markPersistentMemoryRun {projectionIds : ProjectionHeaderClight.Identifiers}
    {input : Clight.ProgramInput} {worklist worklist' : List Concrete.Value}
    {memory later : Memory.State}
    (run : MarkPersistentMemoryRun input worklist memory worklist' later)
    {n : Nat} {i : Image} {v : Concrete.Value} (fit : i.FieldsFit n)
    (holds : Holds projectionIds n memory i v) : Holds projectionIds n later i v := by
  induction run with
  | refl => exact holds
  | tail step _ rest =>
    apply rest
    cases step with
    | scalar => exact holds
    | persistent => exact holds
    | mark _ _ _ _ _ _ _ store | closure _ _ _ _ _ store | array _ _ _ _ _ store
    | atom _ _ _ _ _ store | task _ _ _ _ _ store => exact store_count store n i v fit holds

/-- A value held by `MemRep.image E` whose images fit at every depth stays held after a store at
the count word of any block (`Image.Holds.store_count`). -/
theorem MemRep.image_holds_store_count {B : Type}
    {projectionIds : ProjectionHeaderClight.Identifiers} {E : Encoding B}
    {memory later : Memory.State} {block : Block} {value : Concrete.Value} {b : B}
    {v : Concrete.Value} (fit : ∀ n, (E.image b).FieldsFit n)
    (store : memory.store .int32 block 0 value = some later)
    (holds : (MemRep.image projectionIds E).holds memory b v) :
    (MemRep.image projectionIds E).holds later b v :=
  let ⟨n, holds⟩ := holds
  ⟨n, Image.Holds.store_count store n _ v (fit n) holds⟩

/-- A value held by `MemRep.image E` whose images fit at every depth stays held after every run
of the walk of `lean_mark_persistent` (`Image.Holds.markPersistentMemoryRun`). -/
theorem MemRep.image_holds_markPersistentMemoryRun {B : Type}
    {projectionIds : ProjectionHeaderClight.Identifiers} {E : Encoding B}
    {input : Clight.ProgramInput} {worklist worklist' : List Concrete.Value}
    {memory later : Memory.State} {b : B} {v : Concrete.Value}
    (fit : ∀ n, (E.image b).FieldsFit n)
    (run : MarkPersistentMemoryRun input worklist memory worklist' later)
    (holds : (MemRep.image projectionIds E).holds memory b v) :
    (MemRep.image projectionIds E).holds later b v :=
  let ⟨n, holds⟩ := holds
  ⟨n, Image.Holds.markPersistentMemoryRun run (fit n) holds⟩

/-- The image of every list fits at every depth when the images of its elements do: a list cell
has two object fields. -/
theorem Encoding.listImage_fieldsFit {B : Type} (image : B → Image)
    (fit : ∀ a n, (image a).FieldsFit n) :
    ∀ (n : Nat) (l : List B), (Encoding.listImage image l).FieldsFit n
  | 0, _ => trivial
  | _ + 1, [] => trivial
  | n + 1, a :: l => by
    refine ⟨by simp, fun field member => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact fit a n
    · exact listImage_fieldsFit image fit n l

end CertiLean.Source.Claim
