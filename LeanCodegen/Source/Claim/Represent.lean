/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Claim.ClosedCall

/-!
# Representations of Lean values at the source and in Clight memory

A level-3 claim at Clight reads the result of a call back from the returned Clight value and the
final memory (`memoryOutputs`). This module gives representations for that read-back and the
transport lemmas from the source side, through the state relation of the bottom half, to the
memory side:

* `Represent B`: `holds s b v`, the source value `v` in the runtime state `s` represents `b`;
* `MemRep B`: `holds memory b v`, the Clight value `v` in `memory` represents `b`; a value in a
  memory represents at most one element (`functional`), so `MemRep.outputs` is a `memoryOutputs`;
* `Represent.Transports projectionIds R M`: whenever `v` represents `b` in `s`, the memory is
  related to `s` in a world (`AllocationStateRelation`) and the Clight value is related to `v` in
  that world (`BlockAllocation.ValueRelation`), the Clight value represents `b` in the memory.

Instances, each with its transport lemma:

* scalars (`Represent.scalar`, `MemRep.scalar`, `scalar_transports`): `b` is the scalar `enc b`
  and the Clight value is `scalarValue (enc b)`; enumerations (`Represent.enum`, `MemRep.enum`,
  `enum_transports`): the `uint8` scalar of the constructor index;
* tagged natural numbers (`Represent.nat`, `MemRep.nat`, `nat_transports`): `n` below the
  small-`Nat` bound as `.tagged n`, and the Clight value `lean_box(n)` (`taggedWord n`); there is
  no representation of the big numbers (`mpz` objects) here;
* constructors with object fields (`Represent.ctor`, `MemRep.ctor`, `ctor_transports`): `b` is a
  constructor object with tag `tag b` whose object field `i` represents the field `i` of `b`
  (`FieldRep`), and the Clight value is a pointer to a valid block whose packed header tag reads
  `tag b` and whose object field `i` reads a value representing the field `i` of `b`. For a
  structure the tag is constant. The scalar area of the object is not part of the
  representation; `MemRep.ctor` also takes bytes `scalars b` that the scalar area of the block
  reads, and its transport lemma is for `scalars b = []`.

`CallSource.readsBack_of_transports` turns a source call whose result represents `b` in its final
state into `CallSource.ReadsBack` for `MemRep.outputs`, the read-back premise of
`ClosedCallClaim` and `totalCorrect_of_closedCall`.

Claim level: none by itself; these are the output representations of level (3).
-/

namespace LeanCodegen.Source.Claim

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd (scalarValue valueRelation_scalarValue)

/-- A representation of the elements of `B` by source values: `holds s b v` says that the value
`v` in the runtime state `s` represents `b`. -/
structure Represent (B : Type) where
  /-- The value `v` in the state `s` represents `b`. -/
  holds : LeanCodegen.Runtime.State → B → LeanCodegen.Runtime.Value → Prop

/-- A representation of the elements of `B` by Clight values in a memory: `holds memory b v` says
that the value `v` in `memory` represents `b`; a value in a memory represents at most one
element. -/
structure MemRep (B : Type) where
  /-- The Clight value `v` in `memory` represents `b`. -/
  holds : Memory.State → B → Concrete.Value → Prop
  /-- A value in a memory represents at most one element. -/
  functional : ∀ memory b b' v, holds memory b v → holds memory b' v → b = b'

/-- The outputs of `clightMemorySystem` given by `M`: the returned value in the final memory
represents the result. -/
def MemRep.outputs {B : Type} (M : MemRep B) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) :
    Outputs (ClightCall program runtime) B (Concrete.Value × Memory.State) :=
  memoryOutputs program runtime (fun b v memory => M.holds memory b v)
    fun b b' v memory => M.functional memory b b' v

/-- `R` transports to `M` with the projection identifiers `projectionIds`: if the source value
`v` represents `b` in the state `s`, `memory` is related to `s` in the world `allocation` avoiding
`reserved` (`AllocationStateRelation`) and the Clight value `cv` is related to `v` in that world,
then `cv` represents `b` in `memory`. -/
def Represent.Transports {B : Type} (projectionIds : ProjectionHeaderClight.Identifiers)
    (R : Represent B) (M : MemRep B) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (s : LeanCodegen.Runtime.State)
    (memory : Memory.State) (b : B) (v : LeanCodegen.Runtime.Value) (cv : Concrete.Value),
    R.holds s b v → AllocationStateRelation projectionIds reserved allocation s memory →
      allocation.ValueRelation v cv → M.holds memory b cv

/-- **Read-back from a source representation.** If `R` transports to `M` and the result of the
source call `s` represents `b` in its final state, the results of `s` read back as `b` at every
Clight call `x` for the outputs `M.outputs` (`CallSource.ReadsBack`, the read-back premise of
`ClosedCallClaim`). -/
theorem CallSource.readsBack_of_transports {B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {R : Represent B} {M : MemRep B} (transports : R.Transports projectionIds M)
    (s : CallSource) {b : B} (holds : R.holds s.finalState b s.result)
    (x : ClightCall program runtime) :
    s.ReadsBack projectionIds (M.outputs program runtime) x b :=
  fun finalAllocation resultValue finalMemory _ _ related valueRelated =>
    transports s.reserved finalAllocation s.finalState finalMemory b s.result resultValue holds
      related valueRelated

/-! ## Scalars and enumerations -/

/-- The elements of `B` as the scalars `enc b`. -/
def Represent.scalar {B : Type} (enc : B → LeanCodegen.Runtime.Scalar) : Represent B where
  holds _ b v := v = .scalar (enc b)

/-- The elements of `B` as the Clight values `scalarValue (enc b)` of the scalars `enc b`, when
`scalarValue ∘ enc` is injective. -/
def MemRep.scalar {B : Type} (enc : B → LeanCodegen.Runtime.Scalar)
    (injective : ∀ b b', scalarValue (enc b) = scalarValue (enc b') → b = b') : MemRep B where
  holds _ b v := v = scalarValue (enc b)
  functional _ b b' _ h h' := injective b b' (h.symm.trans h')

/-- **Transport for scalars.** A Clight value related to the scalar `enc b` is
`scalarValue (enc b)`. -/
theorem scalar_transports {B : Type} (projectionIds : ProjectionHeaderClight.Identifiers)
    (enc : B → LeanCodegen.Runtime.Scalar)
    (injective : ∀ b b', scalarValue (enc b) = scalarValue (enc b') → b = b') :
    (Represent.scalar enc).Transports projectionIds (MemRep.scalar enc injective) := by
  intro _ allocation _ _ b v cv holds _ related
  obtain rfl : v = .scalar (enc b) := holds
  exact related.representation.target_unique (valueRelation_scalarValue _ _)

/-- The elements of `B` as the `uint8` scalars of their indices `index b`. -/
def Represent.enum {B : Type} (index : B → UInt8) : Represent B :=
  .scalar fun b => .uint8 (index b)

/-- The elements of `B` as the `int` values of their indices `index b`, for an injective
`index`. -/
def MemRep.enum {B : Type} (index : B → UInt8) (injective : ∀ b b', index b = index b' → b = b') :
    MemRep B :=
  .scalar (fun b => .uint8 (index b)) fun b b' h =>
    injective b b' (UInt8.toUInt32_inj.1 (Concrete.Value.int.inj h))

/-- **Transport for enumerations.** -/
theorem enum_transports {B : Type} (projectionIds : ProjectionHeaderClight.Identifiers)
    (index : B → UInt8) (injective : ∀ b b', index b = index b' → b = b') :
    (Represent.enum index).Transports projectionIds (MemRep.enum index injective) :=
  scalar_transports projectionIds _ _

/-! ## Tagged natural numbers -/

/-- `taggedWord` is injective below the small-`Nat` bound. -/
theorem taggedWord_injective {n n' : Nat}
    (fits : n < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (fits' : n' < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (h : taggedWord n = taggedWord n') : n = n' := by
  have bound : LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 = 2 ^ 63 := rfl
  have := congrArg UInt64.toNat h
  simp only [taggedWord, UInt64.toNat_ofNat'] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The natural numbers below the small-`Nat` bound as the tagged values `.tagged n`. -/
def Represent.nat : Represent Nat where
  holds _ n v :=
    n < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 ∧ v = .tagged n

/-- The natural numbers below the small-`Nat` bound as the Clight values `lean_box(n)`. -/
def MemRep.nat : MemRep Nat where
  holds _ n v :=
    n < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 ∧
      v = .long (taggedWord n)
  functional _ _ _ _ h h' := taggedWord_injective h.1 h'.1 (Concrete.Value.long.inj (h.2.symm.trans h'.2))

/-- **Transport for tagged natural numbers.** A Clight value related to `.tagged n` is
`lean_box(n)`. -/
theorem nat_transports (projectionIds : ProjectionHeaderClight.Identifiers) :
    Represent.nat.Transports projectionIds MemRep.nat := by
  intro _ _ _ _ n v cv holds _ related
  obtain ⟨fits, rfl⟩ := holds
  exact ⟨fits, related.representation.target_unique (.tagged n fits)⟩

/-! ## Constructors -/

/-- A field of a constructor representation of `B`: the projection `get` to a type `C`, the
representations of `C` at the source and in memory, and the transport between them. -/
structure FieldRep (projectionIds : ProjectionHeaderClight.Identifiers) (B : Type) : Type 1 where
  /-- The type of the field. -/
  C : Type
  /-- The field of an element. -/
  get : B → C
  /-- The representation of the field at the source. -/
  source : Represent C
  /-- The representation of the field in memory. -/
  memory : MemRep C
  /-- The source representation of the field transports to its memory representation. -/
  transports : source.Transports projectionIds memory

/-- The elements of `B` as constructor objects: `b` is the reference to an object with tag
`tag b` whose object field `i` represents the field `fields[i]` of `b`. -/
def Represent.ctor {projectionIds : ProjectionHeaderClight.Identifiers} {B : Type}
    (tag : B → Nat) (fields : List (FieldRep projectionIds B)) : Represent B where
  holds s b v := ∃ address object objectFields usizeFields scalarBytes,
    v = .heap address ∧ s.heap address = some object ∧ object.header.tag = tag b ∧
      object.payload = .constructor objectFields usizeFields scalarBytes ∧
      ∀ (index : Nat) (field : FieldRep projectionIds B), fields[index]? = some field →
        ∃ fieldValue, objectFields[index]? = some fieldValue ∧
          field.source.holds s (field.get b) fieldValue

/-- The elements of `B` as pointers to constructor blocks: `b` is the pointer to the start of a
valid block whose packed header tag reads `tag b`, whose object field `i` reads a value
representing the field `fields[i]` of `b`, and whose unsigned byte at
`8 + 8 * fields.length + i` (the scalar area after the object fields, with no `size_t` field) is
byte `i` of `scalars b`, a list of `scalarCount` bytes. Two elements with the same tag, fields and
scalar bytes are equal (`ext`). -/
def MemRep.ctor {B : Type} (projectionIds : ProjectionHeaderClight.Identifiers) (tag : B → Nat)
    (fields : List (FieldRep projectionIds B)) (scalars : B → List UInt8) (scalarCount : Nat)
    (scalarsLength : ∀ b, (scalars b).length = scalarCount)
    (ext : ∀ b b', tag b = tag b' → (∀ field ∈ fields, field.get b = field.get b') →
      scalars b = scalars b' → b = b') : MemRep B where
  holds memory b v := ∃ block, v = .pointer block Offset.zero ∧ memory.validBlock block ∧
    tag b < UInt32.size ∧
    Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat (tag b))) ∧
    (∀ (index : Nat) (field : FieldRep projectionIds B), fields[index]? = some field →
      ∃ fieldValue, Memory.dereference (ProjectionHeaderClight.objectPointerType projectionIds)
          memory block (Layout.constructorObjectFieldOffset index) .full fieldValue ∧
        field.memory.holds memory (field.get b) fieldValue) ∧
    ∀ (index : Nat) (byte : UInt8), (scalars b)[index]? = some byte →
      memory.load .int8Unsigned block (Int.ofNat (8 + 8 * fields.length + index)) =
        some (.int byte.toUInt32)
  functional memory b b' v h h' := by
    obtain ⟨block, rfl, _, fits, tagRead, fieldReads, scalarReads⟩ := h
    obtain ⟨block', same, _, fits', tagRead', fieldReads', scalarReads'⟩ := h'
    cases same
    refine ext b b' ?_ ?_ ?_
    · have := Concrete.Value.int.inj (Option.some.inj (tagRead.symm.trans tagRead'))
      have := congrArg UInt32.toNat this
      rwa [UInt32.toNat_ofNat_of_lt' fits, UInt32.toNat_ofNat_of_lt' fits'] at this
    · intro field member
      obtain ⟨index, hindex⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨value, read, holds⟩ := fieldReads index field hindex
      obtain ⟨value', read', holds'⟩ := fieldReads' index field hindex
      cases Option.some.inj (read.symm.trans read')
      exact field.memory.functional memory _ _ _ holds holds'
    · refine List.ext_getElem ((scalarsLength b).trans (scalarsLength b').symm)
        fun index hb hb' => ?_
      have := (scalarReads index _ (List.getElem?_eq_getElem hb)).symm.trans
        (scalarReads' index _ (List.getElem?_eq_getElem hb'))
      exact UInt8.toUInt32_inj.1 (Concrete.Value.int.inj (Option.some.inj this))

/-- **Transport for constructors with object fields.** When the field representations transport
(`FieldRep.transports`), a Clight value related to the reference to a constructor object with tag
`tag b` whose object fields represent the fields of `b` is a pointer to a block whose tag and
object fields represent `b` (`MemRep.ctor` with no scalar byte): the block of the object in the
world, by the constructor relation of `AllocationStateRelation`. -/
theorem ctor_transports {B : Type} (projectionIds : ProjectionHeaderClight.Identifiers)
    (tag : B → Nat) (fields : List (FieldRep projectionIds B))
    (ext : ∀ b b', tag b = tag b' → (∀ field ∈ fields, field.get b = field.get b') →
      ([] : List UInt8) = [] → b = b') :
    (Represent.ctor tag fields).Transports projectionIds
      (MemRep.ctor projectionIds tag fields (fun _ => []) 0 (fun _ => rfl) ext) := by
  intro reserved allocation s memory b v cv holds related valueRelated
  obtain ⟨address, object, objectFields, usizeFields, scalarBytes, rfl, lookup, tagEq, payload,
    fieldsHold⟩ := holds
  have block := related.constructors address object objectFields usizeFields scalarBytes lookup
    payload
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp valueRelated
  refine ⟨_, rfl, block.layout.validBlock, tagEq ▸ block.layout.tagFits, tagEq ▸ block.layout.tagRead,
    fun index field hfield => ?_, fun _ _ h => by simp at h⟩
  obtain ⟨fieldValue, hvalue, fieldHolds⟩ := fieldsHold index field hfield
  obtain ⟨target, targetRelated, targetRead⟩ := block.layout.objectFieldRead index fieldValue hvalue
  exact ⟨target, targetRead, field.transports reserved allocation s memory _ fieldValue target
    fieldHolds related ⟨targetRelated, block.objectFieldsAllocated index fieldValue hvalue⟩⟩

end LeanCodegen.Source.Claim
