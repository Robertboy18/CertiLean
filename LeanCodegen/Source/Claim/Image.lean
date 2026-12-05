/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Claim.Represent

/-!
# Object images: a computable read-back of object results

A result object of a call is read back from the final source state by a decoder that a kernel
evaluation can check, and from the final Clight memory by the matching memory representation:

* `Image`: a tagged value `lean_box(n)`, or a constructor object with a tag and object fields
  (and no `size_t` or scalar field);
* `Image.read? n s v`: the image of the value `v` in the state `s`, at the depth `n`: a tagged
  value is its payload, a reference to a constructor object with no `size_t` or scalar field is
  the tag and the images of the object fields, every other value (a scalar, another object, or
  depth `0`) is `none`;
* `Image.Holds projectionIds n memory i v`: the Clight value `v` in `memory` holds the image `i`
  at the depth `n`: `lean_box(n)` with `n` below the small-`Nat` bound, or a pointer to the start
  of a valid block whose packed header tag reads the tag and whose object field `k` reads a value
  holding the image of field `k`;
* `Image.holds_of_read` (the transport): a value with an image at the source, related to a Clight
  value in a world whose memory is related to the state (`AllocationStateRelation`), has a Clight
  value that holds the image, by the constructor relation of `AllocationStateRelation` field by
  field;
* `Encoding B`: the image of each element of `B`, and that a Clight value holds the images of at
  most one element in a memory; `Represent.image E` and `MemRep.image projectionIds E` are its
  representations at the source and in memory, and `image_transports` the transport between
  them (`Represent.Transports`, the read-back premise of level (3));
* instances: `Encoding.tagged` (an injective map to naturals below the small-`Nat` bound, boxed
  as `lean_box`), `Encoding.nat` (natural numbers below the bound), `Encoding.uint8`,
  `Encoding.uint16`, `Encoding.uint32` (boxed small scalars), `Encoding.char` (the code point,
  boxed by `lean_box_uint32`), `Encoding.bool`, `Encoding.option`
  (`none` as `lean_box(0)`, `some a` as a constructor with tag `1` and one field) and
  `Encoding.prod` (a constructor with tag `0` and two fields).

Claim level: none by itself; these are output representations of level (3).
-/

namespace LeanCodegen.Source.Claim

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

/-- The image of a Lean value as an object: a tagged value `lean_box(n)`, or a constructor object
with the tag `tag` and the object fields `fields`. -/
inductive Image where
  /-- The tagged value `lean_box(n)`. -/
  | tagged (n : Nat)
  /-- A constructor object with the tag `tag`, the object fields `fields` and no `size_t` or
  scalar field. -/
  | ctor (tag : Nat) (fields : List Image)

/-- The images of the values `vs` by `read`, when every one has an image. -/
def Image.readAll (read : LeanCodegen.Runtime.Value → Option Image) :
    List LeanCodegen.Runtime.Value → Option (List Image)
  | [] => some []
  | v :: vs =>
    match read v, readAll read vs with
    | some i, some is => some (i :: is)
    | _, _ => none

/-- The image of the value `v` in the state `s` at the depth `n`: the payload of a tagged value,
or the tag and the images (at depth `n - 1`) of the object fields of a constructor object with no
`size_t` or scalar field; `none` on every other value and at depth `0`. -/
def Image.read? : Nat → LeanCodegen.Runtime.State → LeanCodegen.Runtime.Value → Option Image
  | 0, _, _ => none
  | _ + 1, _, .tagged n => some (.tagged n)
  | n + 1, s, .heap address =>
    match s.heap address with
    | some { header, payload := .constructor fields [] [] } =>
      (readAll (read? n s) fields).map (.ctor header.tag)
    | _ => none
  | _ + 1, _, .scalar _ => none

/-- The Clight value `v` in `memory` holds the image `i` at the depth `n`: `lean_box(n)` for a
tagged image with `n` below the small-`Nat` bound, and for a constructor image a pointer to the
start of a valid block whose packed header tag reads the tag and whose object field `k` reads a
value that holds the image of field `k` at depth `n - 1`. Nothing holds at depth `0`. -/
def Image.Holds (projectionIds : ProjectionHeaderClight.Identifiers) :
    Nat → Memory.State → Image → Concrete.Value → Prop
  | 0, _, _, _ => False
  | _ + 1, _, .tagged k, v =>
    k < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 ∧
      v = .long (taggedWord k)
  | n + 1, memory, .ctor tag fields, v => ∃ block, v = .pointer block Offset.zero ∧
    memory.validBlock block ∧ tag < UInt32.size ∧
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag)) ∧
    ∀ (index : Nat) (image : Image), fields[index]? = some image →
      ∃ fieldValue, Memory.dereference (ProjectionHeaderClight.objectPointerType projectionIds)
          memory block (Layout.constructorObjectFieldOffset index) .full fieldValue ∧
        Holds projectionIds n memory image fieldValue

/-- The images of `vs` by `read`, field by field. -/
theorem Image.readAll_getElem? {read : LeanCodegen.Runtime.Value → Option Image} :
    ∀ {vs : List LeanCodegen.Runtime.Value} {is : List Image}, readAll read vs = some is →
      ∀ (index : Nat) (i : Image), is[index]? = some i →
        ∃ v, vs[index]? = some v ∧ read v = some i
  | [], is, h, index, i, hi => by
    cases h
    simp at hi
  | v :: vs, is, h, index, i, hi => by
    simp only [readAll] at h
    cases hv : read v with
    | none => simp [hv] at h
    | some j =>
      cases hvs : readAll read vs with
      | none => simp [hv, hvs] at h
      | some js =>
        simp only [hv, hvs, Option.some.injEq] at h
        subst h
        cases index with
        | zero =>
          cases hi
          exact ⟨v, rfl, hv⟩
        | succ index => exact readAll_getElem? hvs index i hi

/-- **Transport of images.** If the value `v` has the image `i` at depth `n` in the state `s`,
`memory` is related to `s` in the world `allocation` avoiding `reserved`
(`AllocationStateRelation`) and the Clight value `cv` is related to `v` in that world, then `cv`
holds `i` in `memory` at depth `n`: a tagged value by the value relation, a constructor object by
the constructor relation of the world (its block, packed header tag and object fields), field by
field. -/
theorem Image.holds_of_read {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {s : LeanCodegen.Runtime.State}
    {memory : Memory.State}
    (related : AllocationStateRelation projectionIds reserved allocation s memory) :
    ∀ (n : Nat) (v : LeanCodegen.Runtime.Value) (i : Image) (cv : Concrete.Value),
      read? n s v = some i → allocation.ValueRelation v cv → Holds projectionIds n memory i cv
  | 0, _, _, _, h, _ => by simp [read?] at h
  | n + 1, .scalar _, _, _, h, _ => by simp [read?] at h
  | n + 1, .tagged k, i, cv, h, valueRelated => by
    simp only [read?, Option.some.injEq] at h
    subst h
    cases valueRelated.representation with
    | tagged _ fits => exact ⟨fits, rfl⟩
  | n + 1, .heap address, i, cv, h, valueRelated => by
    simp only [read?] at h
    split at h
    · rename_i header fields lookup
      obtain ⟨images, hall, rfl⟩ := Option.map_eq_some_iff.1 h
      have block := related.constructors address _ fields [] [] lookup rfl
      obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp valueRelated
      refine ⟨_, rfl, block.layout.validBlock, block.layout.tagFits, block.layout.tagRead,
        fun index image himage => ?_⟩
      obtain ⟨fieldValue, hvalue, hread⟩ := readAll_getElem? hall index image himage
      obtain ⟨target, targetRelated, targetRead⟩ :=
        block.layout.objectFieldRead index fieldValue hvalue
      exact ⟨target, targetRead, holds_of_read related n fieldValue image target hread
        ⟨targetRelated, block.objectFieldsAllocated index fieldValue hvalue⟩⟩
    · cases h

/-- Two constructor images held by one Clight value have the same tag, and their fields at each
index are held by one Clight value. -/
theorem Image.Holds.ctor_ctor {projectionIds : ProjectionHeaderClight.Identifiers} {n n' : Nat}
    {memory : Memory.State} {tag tag' : Nat} {fields fields' : List Image} {v : Concrete.Value}
    (h : Holds projectionIds (n + 1) memory (.ctor tag fields) v)
    (h' : Holds projectionIds (n' + 1) memory (.ctor tag' fields') v) :
    tag = tag' ∧ ∀ (index : Nat) (i i' : Image), fields[index]? = some i →
      fields'[index]? = some i' →
        ∃ fieldValue, Holds projectionIds n memory i fieldValue ∧
          Holds projectionIds n' memory i' fieldValue := by
  obtain ⟨block, rfl, _, fits, tagRead, fieldReads⟩ := h
  obtain ⟨block', same, _, fits', tagRead', fieldReads'⟩ := h'
  cases same
  refine ⟨?_, fun index i i' hi hi' => ?_⟩
  · have := Concrete.Value.int.inj (Option.some.inj (tagRead.symm.trans tagRead'))
    have := congrArg UInt32.toNat this
    rwa [UInt32.toNat_ofNat_of_lt' fits, UInt32.toNat_ofNat_of_lt' fits'] at this
  · obtain ⟨value, read, holds⟩ := fieldReads index i hi
    obtain ⟨value', read', holds'⟩ := fieldReads' index i' hi'
    cases Option.some.inj (read.symm.trans read')
    exact ⟨value, holds, holds'⟩

/-- A tagged image and a constructor image are never held by one Clight value. -/
theorem Image.Holds.tagged_ctor {projectionIds : ProjectionHeaderClight.Identifiers} {n n' : Nat}
    {memory : Memory.State} {k tag : Nat} {fields : List Image} {v : Concrete.Value}
    (h : Holds projectionIds (n + 1) memory (.tagged k) v)
    (h' : Holds projectionIds (n' + 1) memory (.ctor tag fields) v) : False := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, same, -⟩ := h'
  cases same

/-- Two tagged images held by one Clight value are equal. -/
theorem Image.Holds.tagged_tagged {projectionIds : ProjectionHeaderClight.Identifiers}
    {n n' : Nat} {memory : Memory.State} {k k' : Nat} {v : Concrete.Value}
    (h : Holds projectionIds (n + 1) memory (.tagged k) v)
    (h' : Holds projectionIds (n' + 1) memory (.tagged k') v) : k = k' := by
  obtain ⟨fits, rfl⟩ := h
  obtain ⟨fits', same⟩ := h'
  exact taggedWord_injective fits fits' (Concrete.Value.long.inj same)

/-- Nothing holds at depth `0`. -/
theorem Image.Holds.pos {projectionIds : ProjectionHeaderClight.Identifiers} {n : Nat}
    {memory : Memory.State} {i : Image} {v : Concrete.Value}
    (h : Holds projectionIds n memory i v) : ∃ m, n = m + 1 := by
  cases n with
  | zero => exact h.elim
  | succ m => exact ⟨m, rfl⟩

/-! ## Encodings -/

/-- An encoding of the elements of `B` by object images: the image of each element, and that a
Clight value in a memory holds the images of at most one element (at any depths and projection
identifiers). -/
structure Encoding (B : Type) where
  /-- The image of an element. -/
  image : B → Image
  /-- A Clight value in a memory holds the images of at most one element. -/
  functional : ∀ (projectionIds : ProjectionHeaderClight.Identifiers) (n n' : Nat)
    (memory : Memory.State) (b b' : B) (v : Concrete.Value),
    Image.Holds projectionIds n memory (image b) v →
      Image.Holds projectionIds n' memory (image b') v → b = b'

/-- The elements of `B` at the source by the encoding `E`: the value `v` in the state `s` has the
image of `b` at some depth. -/
def Represent.image {B : Type} (E : Encoding B) : Represent B where
  holds s b v := ∃ n, Image.read? n s v = some (E.image b)

/-- The elements of `B` in memory by the encoding `E`: the Clight value `v` in `memory` holds the
image of `b` at some depth. -/
def MemRep.image {B : Type} (projectionIds : ProjectionHeaderClight.Identifiers)
    (E : Encoding B) : MemRep B where
  holds memory b v := ∃ n, Image.Holds projectionIds n memory (E.image b) v
  functional memory b b' v h h' :=
    let ⟨n, h⟩ := h
    let ⟨n', h'⟩ := h'
    E.functional projectionIds n n' memory b b' v h h'

/-- **Transport for encodings.** A Clight value related to a value with the image of `b` holds the
image of `b` (`Image.holds_of_read`). -/
theorem image_transports {B : Type} (projectionIds : ProjectionHeaderClight.Identifiers)
    (E : Encoding B) :
    (Represent.image E).Transports projectionIds (MemRep.image projectionIds E) :=
  fun _ _ _ _ _ v cv holds related valueRelated =>
    let ⟨n, read⟩ := holds
    ⟨n, Image.holds_of_read related n v _ cv read valueRelated⟩

/-- The elements of `B` as the tagged values `lean_box (index b)`, for an injective `index` below
the small-`Nat` bound: a natural number below the bound, a boxed small scalar or an
enumeration. -/
def Encoding.tagged {B : Type} (index : B → Nat) (injective : ∀ b b', index b = index b' → b = b') :
    Encoding B where
  image b := .tagged (index b)
  functional _ n n' _ b b' _ h h' := by
    obtain ⟨m, rfl⟩ := h.pos
    obtain ⟨m', rfl⟩ := h'.pos
    exact injective b b' (Image.Holds.tagged_tagged h h')

/-- Natural numbers as tagged values `lean_box(n)`; only those below the small-`Nat` bound are
held by a Clight value. -/
def Encoding.nat : Encoding Nat := .tagged id fun _ _ h => h

/-- Boxed `UInt8` values: the tagged value of the number (`lean_box`). -/
def Encoding.uint8 : Encoding UInt8 := .tagged UInt8.toNat fun _ _ h => UInt8.toNat_inj.mp h

/-- Boxed `UInt16` values: the tagged value of the number (`lean_box`). -/
def Encoding.uint16 : Encoding UInt16 := .tagged UInt16.toNat fun _ _ h => UInt16.toNat_inj.mp h

/-- Boxed `UInt32` values: the tagged value of the number (`lean_box_uint32`, `lean_box` on the
64-bit runtime). -/
def Encoding.uint32 : Encoding UInt32 := .tagged UInt32.toNat fun _ _ h => UInt32.toNat_inj.mp h

/-- Boxed `Char` values: the tagged value of the code point (`lean_box_uint32` of its `UInt32`,
`lean_box` on the 64-bit runtime). -/
def Encoding.char : Encoding Char := .tagged Char.toNat fun _ _ h => Char.toNat_inj.mp h

/-- Boxed `Bool` values: `lean_box(0)` for `false` and `lean_box(1)` for `true`. -/
def Encoding.bool : Encoding Bool :=
  .tagged (fun b => if b then 1 else 0) fun b b' h => by cases b <;> cases b' <;> simp_all

/-- The one element of a type `B` with one element (`unique`) as the tagged value `lean_box(0)`:
the runtime form of a constructor with no runtime field and the index 0, such as `Unit.unit` or
a structure without fields. -/
def Encoding.single {B : Type} (unique : ∀ b b' : B, b = b') : Encoding B :=
  .tagged (fun _ => 0) fun b b' _ => unique b b'

/-- `Option B` by an encoding of `B`: `none` as `lean_box(0)` and `some b` as a constructor object
with tag `1` whose one object field holds the image of `b`. -/
def Encoding.option {B : Type} (E : Encoding B) : Encoding (Option B) where
  image
    | none => .tagged 0
    | some b => .ctor 1 [E.image b]
  functional projectionIds n n' memory o o' v h h' := by
    obtain ⟨m, rfl⟩ := h.pos
    obtain ⟨m', rfl⟩ := h'.pos
    match o, o', h, h' with
    | none, none, _, _ => rfl
    | none, some _, h, h' => exact (Image.Holds.tagged_ctor h h').elim
    | some _, none, h, h' => exact (Image.Holds.tagged_ctor h' h).elim
    | some b, some b', h, h' =>
      obtain ⟨-, fields⟩ := Image.Holds.ctor_ctor h h'
      obtain ⟨_, holds, holds'⟩ := fields 0 _ _ rfl rfl
      rw [E.functional projectionIds m m' memory b b' _ holds holds']

/-- `B × C` by encodings of `B` and `C`: a constructor object with tag `0` whose object fields
hold the images of the components. -/
def Encoding.prod {B C : Type} (E : Encoding B) (F : Encoding C) : Encoding (B × C) where
  image p := .ctor 0 [E.image p.1, F.image p.2]
  functional projectionIds n n' memory p p' v h h' := by
    obtain ⟨m, rfl⟩ := h.pos
    obtain ⟨m', rfl⟩ := h'.pos
    obtain ⟨-, fields⟩ := Image.Holds.ctor_ctor h h'
    obtain ⟨_, first, first'⟩ := fields 0 _ _ rfl rfl
    obtain ⟨_, second, second'⟩ := fields 1 _ _ rfl rfl
    exact Prod.ext (E.functional projectionIds m m' memory _ _ _ first first')
      (F.functional projectionIds m m' memory _ _ _ second second')

end LeanCodegen.Source.Claim
