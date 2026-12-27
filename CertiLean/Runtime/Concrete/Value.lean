/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Model
public import CertiLean.Runtime.Concrete.Digits
public import CertiLean.Runtime.Concrete.TaggedWord
public import CertiLean.Runtime.Header.Value
public import CertiLean.Runtime.Literal
public import CertiLean.Runtime.Lowering.LP64

/-!
# Concrete values and worlds

How Lean runtime values live in CompCert memory: the execution-specific map from
source heap addresses to blocks, its evolving embedding, the world index of the
direct refinement, and the LP64 value relation (boxed scalars as odd words, heap
objects through the block map).
-/

@[expose] public section

/-!
## Source heap addresses and concrete CompCert blocks

CompCert allocates stack locals and Lean heap objects from the same block
frontier, so source heap addresses cannot be identified with one consecutive
range of target blocks. A `BlockMap` records the execution-specific,
injective correspondence instead.

The separation predicate is deliberately independent of a particular
generated function. It can exclude the local blocks of generated `main`,
temporary argument arrays, or any other caller-owned storage.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318.Concrete

/-- The source heap addresses: `CertiLean.Runtime.Address`. -/
abbrev SourceAddress := CertiLean.Runtime.Address

/-- Injective correspondence from abstract Lean heap addresses to blocks. -/
structure BlockMap where
  block : SourceAddress → Block
  injective : Function.Injective block

/-- A `BlockMap` applies as its function `BlockMap.block` from source addresses to blocks. -/
instance : CoeFun BlockMap (fun _ => SourceAddress → Block) :=
  ⟨BlockMap.block⟩

/-- No source heap address is represented by a block satisfying `reserved`. -/
def BlockMap.Avoids
    (blocks : BlockMap)
    (reserved : Block → Prop) :
    Prop :=
  ∀ address, ¬ reserved (blocks address)

/-- LP64 target pointer representing one abstract heap address. -/
def RepresentsHeapPointer
    (blocks : BlockMap)
    (address : SourceAddress)
    (target : Value) :
    Prop :=
  target = .pointer (blocks address) Offset.zero

/-- A represented heap pointer cannot point into reserved target storage. -/
theorem RepresentsHeapPointer.ne_reserved_pointer
    {blocks : BlockMap}
    {reserved : Block → Prop}
    {address : SourceAddress}
    {target : Value}
    (separated : blocks.Avoids reserved)
    (representation : RepresentsHeapPointer blocks address target)
    {reservedBlock : Block}
    (isReserved : reserved reservedBlock)
    (offset : Offset) :
    target ≠ .pointer reservedBlock offset := by
  unfold RepresentsHeapPointer at representation
  subst target
  intro pointer_eq
  injection pointer_eq with block_eq
  apply separated address
  simpa [block_eq] using isReserved

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Evolving source-address to CompCert-block embedding

CompCert allocates generated stack storage and Lean heap objects from the same
block namespace. The correspondence therefore constrains only source
addresses that have already been allocated. Target-only allocations advance
the target bound without changing any existing image, while a paired
source/target allocation extends the embedding at the two old frontiers.

Unlike `BlockMap`, this structure does not assign semantically relevant blocks
to future source addresses. It is the world index used by the direct
pre-`SimplLocals` generated-C refinement.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
An injective map from allocated source addresses into allocated CompCert
blocks.
-/
structure BlockEmbedding
    (sourceNext : SourceAddress)
    (targetNext : Block) where
  toBlock : SourceAddress → Block
  maps_below :
    ∀ {address},
      address < sourceNext →
        (toBlock address).toNat < targetNext.toNat
  injective_below :
    ∀ {left right},
      left < sourceNext →
      right < sourceNext →
      toBlock left = toBlock right →
        left = right

/-- A `BlockEmbedding` applies as its function `BlockEmbedding.toBlock`. -/
instance :
    CoeFun (BlockEmbedding sourceNext targetNext)
      (fun _ => SourceAddress → Block) :=
  ⟨BlockEmbedding.toBlock⟩

namespace BlockEmbedding

/--
Every allocated source address maps outside a target-owned block family.
-/
def Avoids
    (embedding : BlockEmbedding sourceNext targetNext)
    (reserved : Block → Prop) :
    Prop :=
  ∀ address, address < sourceNext → ¬ reserved (embedding address)

/-- Increase the target allocation bound without changing any source image. -/
def weakenTarget
    (embedding : BlockEmbedding sourceNext targetNext)
    (bound : targetNext.toNat ≤ largerTargetNext.toNat) :
    BlockEmbedding sourceNext largerTargetNext where
  toBlock := embedding.toBlock
  maps_below := by
    intro address below
    exact Nat.lt_of_lt_of_le (embedding.maps_below below) bound
  injective_below := embedding.injective_below

/-- One target-only allocation preserves every mapped source address. -/
def growTarget
    (embedding : BlockEmbedding sourceNext targetNext) :
    BlockEmbedding sourceNext
      (FrontendHelpers.positiveSucc targetNext) :=
  embedding.weakenTarget (by
    rw [FrontendHelpers.positiveSucc_toNat]
    exact Nat.le_succ _)

/--
One embedding extends another when every address allocated in the earlier
source state retains its concrete block, and every address allocated since
maps to a block at or beyond the earlier target frontier (`fresh`).
-/
structure Extends
    (earlier : BlockEmbedding sourceNext earlierTargetNext)
    (later : BlockEmbedding laterSourceNext laterTargetNext) : Prop where
  sourceBound :
    sourceNext ≤ laterSourceNext
  targetBound :
    earlierTargetNext.toNat ≤ laterTargetNext.toNat
  toBlock_eq :
    ∀ {address},
      address < sourceNext →
        later.toBlock address = earlier.toBlock address
  fresh :
    ∀ {address},
      sourceNext ≤ address →
      address < laterSourceNext →
        earlierTargetNext.toNat ≤ (later.toBlock address).toNat

/-- Every embedding extends itself. -/
theorem Extends.refl
    (embedding : BlockEmbedding sourceNext targetNext) :
    embedding.Extends embedding where
  sourceBound := Nat.le_refl _
  targetBound := Nat.le_refl _
  toBlock_eq := by
    intro address below
    rfl
  fresh := by
    intro address lower upper
    exact absurd upper (Nat.not_lt.mpr lower)

/-- `BlockEmbedding.Extends` is transitive. -/
theorem Extends.trans
    {firstSourceNext middleSourceNext finalSourceNext : SourceAddress}
    {firstTargetNext middleTargetNext finalTargetNext : Block}
    {first : BlockEmbedding firstSourceNext firstTargetNext}
    {middle : BlockEmbedding middleSourceNext middleTargetNext}
    {final : BlockEmbedding finalSourceNext finalTargetNext}
    (firstToMiddle : first.Extends middle)
    (middleToFinal : middle.Extends final) :
    first.Extends final where
  sourceBound :=
    Nat.le_trans firstToMiddle.sourceBound middleToFinal.sourceBound
  targetBound :=
    Nat.le_trans firstToMiddle.targetBound middleToFinal.targetBound
  toBlock_eq := by
    intro address below
    calc
      final.toBlock address = middle.toBlock address :=
        middleToFinal.toBlock_eq
          (Nat.lt_of_lt_of_le below firstToMiddle.sourceBound)
      _ = first.toBlock address :=
        firstToMiddle.toBlock_eq below
  fresh := by
    intro address lower upper
    by_cases middleBelow : address < middleSourceNext
    · rw [middleToFinal.toBlock_eq middleBelow]
      exact firstToMiddle.fresh lower middleBelow
    · exact Nat.le_trans firstToMiddle.targetBound
        (middleToFinal.fresh (Nat.le_of_not_lt middleBelow) upper)

/-- `weakenTarget` with a target bound at least as large gives an embedding that extends the
original one. -/
theorem weakenTarget_extends
    {largerTargetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext)
    (bound : targetNext.toNat ≤ largerTargetNext.toNat) :
    embedding.Extends (embedding.weakenTarget bound) where
  sourceBound := Nat.le_refl _
  targetBound := bound
  toBlock_eq := by
    intro address below
    rfl
  fresh := by
    intro address lower upper
    exact absurd upper (Nat.not_lt.mpr lower)

/-- `growTarget` gives an embedding that extends the original one. -/
theorem growTarget_extends
    (embedding : BlockEmbedding sourceNext targetNext) :
    embedding.Extends embedding.growTarget :=
  embedding.weakenTarget_extends (by
    rw [FrontendHelpers.positiveSucc_toNat]
    exact Nat.le_succ _)

/-- `weakenTarget` keeps `Avoids reserved`, since it leaves every image unchanged. -/
theorem weakenTarget_avoids
    {largerTargetNext : Block}
    {reserved : Block → Prop}
    (embedding : BlockEmbedding sourceNext targetNext)
    (bound : targetNext.toNat ≤ largerTargetNext.toNat)
    (avoids : embedding.Avoids reserved) :
    (embedding.weakenTarget bound).Avoids reserved := by
  intro address below
  exact avoids address below

/--
Extend the embedding when the source heap and target memory each allocate one
object. The new source address maps to the target's old fresh block.
-/
def extend
    (embedding : BlockEmbedding sourceNext targetNext) :
    BlockEmbedding (sourceNext + 1)
      (FrontendHelpers.positiveSucc targetNext) where
  toBlock := fun address =>
    if address = sourceNext then targetNext
    else embedding.toBlock address
  maps_below := by
    intro address below
    by_cases newAddress : address = sourceNext
    · subst address
      simp only [ite_true, FrontendHelpers.positiveSucc_toNat]
      omega
    · have oldAddress : address < sourceNext :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ below) newAddress
      simp only [newAddress, ite_false,
        FrontendHelpers.positiveSucc_toNat]
      exact Nat.lt_trans
        (embedding.maps_below oldAddress)
        (Nat.lt_succ_self targetNext.toNat)
  injective_below := by
    intro left right leftBelow rightBelow equal
    by_cases leftNew : left = sourceNext
    · by_cases rightNew : right = sourceNext
      · exact leftNew.trans rightNew.symm
      · have rightOld : right < sourceNext :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ rightBelow) rightNew
        have rightMapped := embedding.maps_below rightOld
        have mapped :
            targetNext = embedding.toBlock right := by
          simpa [leftNew, rightNew] using equal
        exact (Nat.ne_of_lt rightMapped
          (congrArg Clight.Positive.toNat mapped).symm).elim
    · by_cases rightNew : right = sourceNext
      · have leftOld : left < sourceNext :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ leftBelow) leftNew
        have leftMapped := embedding.maps_below leftOld
        have mapped :
            embedding.toBlock left = targetNext := by
          simpa [leftNew, rightNew] using equal
        exact (Nat.ne_of_lt leftMapped
          (congrArg Clight.Positive.toNat mapped)).elim
      · have leftOld : left < sourceNext :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ leftBelow) leftNew
        have rightOld : right < sourceNext :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ rightBelow) rightNew
        apply embedding.injective_below leftOld rightOld
        simpa [leftNew, rightNew] using equal

/-- `extend` maps the new source address `sourceNext` to the old target frontier `targetNext`. -/
@[simp]
theorem extend_new
    (embedding : BlockEmbedding sourceNext targetNext) :
    embedding.extend.toBlock sourceNext = targetNext := by
  simp [BlockEmbedding.extend]

/-- `extend` keeps the block of every source address below `sourceNext`. -/
theorem extend_old
    (embedding : BlockEmbedding sourceNext targetNext)
    (below : address < sourceNext) :
    embedding.extend.toBlock address =
      embedding.toBlock address := by
  have different : address ≠ sourceNext :=
    Nat.ne_of_lt below
  simp [BlockEmbedding.extend, different]

/-- `extend` gives an embedding that extends the original one. -/
theorem extend_extends
    (embedding : BlockEmbedding sourceNext targetNext) :
    embedding.Extends embedding.extend where
  sourceBound := Nat.le_succ _
  targetBound := by
    rw [FrontendHelpers.positiveSucc_toNat]
    exact Nat.le_succ _
  toBlock_eq := by
    intro address below
    exact embedding.extend_old below
  fresh := by
    intro address lower upper
    rw [Nat.le_antisymm (Nat.le_of_lt_succ upper) lower, embedding.extend_new]
    exact Nat.le_refl _

/-- `extend` keeps `Avoids reserved` when the fresh block `targetNext` is not reserved. -/
theorem extend_avoids
    {reserved : Block → Prop}
    (embedding : BlockEmbedding sourceNext targetNext)
    (avoids : embedding.Avoids reserved)
    (fresh : ¬ reserved targetNext) :
    embedding.extend.Avoids reserved := by
  intro address below
  by_cases newAddress : address = sourceNext
  · simpa [newAddress] using fresh
  · have oldAddress : address < sourceNext :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ below) newAddress
    simpa [BlockEmbedding.extend, newAddress] using
      avoids address oldAddress

/-- Injectivity specialized to allocated source addresses. -/
theorem address_unique
    (embedding : BlockEmbedding sourceNext targetNext)
    {left right : SourceAddress}
    (leftBelow : left < sourceNext)
    (rightBelow : right < sourceNext)
    (same : embedding left = embedding right) :
    left = right :=
  embedding.injective_below leftBelow rightBelow same

end BlockEmbedding

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Concrete LP64 representation of runtime values

This is the value component of the IR-to-generated-C relation.
Tagged Lean objects use the exact odd pointer-sized word from `lean_box`,
heap objects use the execution's `BlockMap`, and unboxed scalars use their
corresponding CompCert value constructors.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The source runtime values: `CertiLean.Runtime.Value`. -/
abbrev SourceValue := CertiLean.Runtime.Value
/-- The source scalars: `CertiLean.Runtime.Scalar`. -/
abbrev SourceScalar := CertiLean.Runtime.Scalar

/--
Concrete target representation of every runtime value form.

The address translation is a plain function so the same relation can be used
with both a total `BlockMap` and a finite `BlockEmbedding` world.
-/
inductive ValueRelation
    (blocks : SourceAddress → Block) :
    SourceValue → Value → Prop where
  | tagged
      (payload : Nat)
      (fits :
        payload <
          CertiLean.Runtime.smallNatBound
            CertiLean.RuntimeLimits.lean64) :
      ValueRelation blocks
        (.tagged payload)
        (.long (taggedWord payload))
  | heap
      (address : SourceAddress) :
      ValueRelation blocks
        (.heap address)
        (.pointer (blocks address) Offset.zero)
  | uint8
      (value : UInt8) :
      ValueRelation blocks
        (.scalar (.uint8 value))
        (.int value.toUInt32)
  | uint16
      (value : UInt16) :
      ValueRelation blocks
        (.scalar (.uint16 value))
        (.int value.toUInt32)
  | uint32
      (value : UInt32) :
      ValueRelation blocks
        (.scalar (.uint32 value))
        (.int value)
  | uint64
      (value : UInt64) :
      ValueRelation blocks
        (.scalar (.uint64 value))
        (.long value)
  | usize
      (value : UInt64) :
      ValueRelation blocks
        (.scalar (.usize value))
        (.long value)
  | floatBits
      (bits : UInt64) :
      ValueRelation blocks
        (.scalar (.floatBits bits))
        (.float bits)
  | float32Bits
      (bits : UInt32) :
      ValueRelation blocks
        (.scalar (.float32Bits bits))
        (.single bits)

/-- The concrete target value is unique for a fixed source value and map. -/
theorem ValueRelation.target_unique
    {blocks : SourceAddress → Block}
    {source : SourceValue}
    {left right : Value}
    (leftRelation : ValueRelation blocks source left)
    (rightRelation : ValueRelation blocks source right) :
    left = right := by
  cases leftRelation <;> cases rightRelation <;> rfl

/-- The word of an object value is not null: it is a pointer or an odd number. -/
theorem ValueRelation.ne_null {blocks : SourceAddress → Block} {value : SourceValue} {word : Value}
    (related : ValueRelation blocks value word) (object : value.IsObject) : word ≠ .long 0 := by
  cases related with
  | tagged payload =>
      intro null
      have odd := taggedWord_mod_two payload
      rw [Value.long.inj null] at odd
      exact absurd odd (by decide)
  | heap => exact nofun
  | _ => exact object.elim

/--
The generic scalar-case relation specializes to the concrete LP64
world relation. The 32-bit `usize` branch is impossible for this backend.
-/
theorem ValueRelation.ofConcreteScalarCase
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {blocks : SourceAddress → Block}
    {source : SourceValue}
    {target : Value}
    {targetType : Clight.CType}
    (relation :
      CertiLean.EmitC.RuntimeRefinement.ConcreteScalarCaseValueRelation
        (clightModel program runtime)
        CertiLean.EmitC.LP64ClightContext.context
        source target targetType) :
    ValueRelation blocks source target := by
  exact
    @CertiLean.EmitC.RuntimeRefinement.ConcreteScalarCaseValueRelation.rec
      (clightModel program runtime)
      CertiLean.EmitC.LP64ClightContext.context
      (fun source target _ _ => ValueRelation blocks source target)
      (fun value => by
        simpa [clightModel] using
          (ValueRelation.uint8 (blocks := blocks) value))
      (fun value => by
        simpa [clightModel] using
          (ValueRelation.uint16 (blocks := blocks) value))
      (fun value => by
        simpa [clightModel] using
          (ValueRelation.uint32 (blocks := blocks) value))
      (fun value => by
        simpa [clightModel] using
          (ValueRelation.uint64 (blocks := blocks) value))
      (fun value pointerBits _ => by
        simp [CertiLean.EmitC.LP64ClightContext.context,
          CertiLean.EmitC.Surface.TargetModel.lp64]
          at pointerBits)
      (fun value _ => by
        simpa [clightModel] using
          (ValueRelation.usize (blocks := blocks) value))
      source target targetType relation

/-- Heap values are precisely represented by their mapped zero-offset pointer. -/
theorem ValueRelation.heap_iff
    {blocks : SourceAddress → Block}
    {address : SourceAddress}
    {target : Value} :
    ValueRelation blocks (.heap address) target ↔
      target = .pointer (blocks address) Offset.zero := by
  constructor
  · intro relation
    cases relation
    rfl
  · intro target_eq
    subst target
    exact .heap address

/--
An object-valued source is represented by a value accepted at
`lean_object *` type.
-/
theorem ValueRelation.canonicalFor_objectPointer
    {blocks : SourceAddress → Block}
    {source : SourceValue}
    {target : Value}
    (relation : ValueRelation blocks source target)
    (isObject : CertiLean.Runtime.Value.IsObject source)
    (elementType : Clight.CType)
    (attr : Clight.Attr) :
    Scalar.CanonicalFor (.pointer elementType attr) target := by
  cases relation <;>
    simp_all [
      CertiLean.Runtime.Value.IsObject,
      Scalar.CanonicalFor]

/--
No related value can equal a pointer into reserved target storage.

For tagged objects and scalar locals this follows from the CompCert value
constructor. For heap objects it is exactly the `BlockMap` separation
invariant.
-/
theorem ValueRelation.ne_reserved_pointer
    {blocks : BlockMap}
    {reserved : Block → Prop}
    {source : SourceValue}
    {target : Value}
    (separated : blocks.Avoids reserved)
    (relation : ValueRelation blocks source target)
    {reservedBlock : Block}
    (isReserved : reserved reservedBlock)
    (offset : Offset) :
    target ≠ .pointer reservedBlock offset := by
  cases relation with
  | tagged payload fits =>
      intro equal
      contradiction
  | heap address =>
      exact
        RepresentsHeapPointer.ne_reserved_pointer
          separated rfl isReserved offset
  | uint8 value | uint16 value | uint32 value | uint64 value | usize value =>
      intro equal
      contradiction
  | floatBits bits | float32Bits bits =>
      intro equal
      contradiction

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Values represented in an evolving block-embedding world

The generated-C proof changes its source-address to CompCert-block embedding
as execution allocates storage. A related heap value must therefore carry the
fact that its address belongs to the allocated part of the current world.
This module packages that fact and proves monotone transport to later worlds.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Every heap address appearing in a value is allocated below this bound. -/
def ValueAllocatedBelow
    (sourceNext : SourceAddress) :
    SourceValue → Prop
  | .heap address => address < sourceNext
  | .tagged _ | .scalar _ => True

namespace ValueAllocatedBelow

/-- Allocation membership is monotone when the source frontier advances. -/
theorem mono
    {earlier later : SourceAddress}
    (bound : earlier ≤ later)
    {value : SourceValue}
    (allocated : ValueAllocatedBelow earlier value) :
    ValueAllocatedBelow later value := by
  cases value with
  | tagged payload =>
      trivial
  | heap address =>
      exact Nat.lt_of_lt_of_le allocated bound
  | scalar value =>
      trivial

end ValueAllocatedBelow

/--
Concrete value representation tied to one finite block-embedding world.
-/
structure EmbeddedValueRelation
    {sourceNext : SourceAddress}
    {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext)
    (source : SourceValue)
    (target : Value) : Prop where
  representation :
    ValueRelation embedding.toBlock source target
  allocated :
    ValueAllocatedBelow sourceNext source

namespace EmbeddedValueRelation

/-- In one embedding, the target value related to a source value is unique. -/
theorem target_unique
    {embedding : BlockEmbedding sourceNext targetNext}
    {source : SourceValue}
    {left right : Value}
    (leftRelation : EmbeddedValueRelation embedding source left)
    (rightRelation : EmbeddedValueRelation embedding source right) :
    left = right :=
  leftRelation.representation.target_unique
    rightRelation.representation

/-- A heap address is related in an embedding to exactly the zero-offset pointer to its block, and only when
the address lies below `sourceNext`. -/
theorem heap_iff
    {embedding : BlockEmbedding sourceNext targetNext}
    {address : SourceAddress}
    {target : Value} :
    EmbeddedValueRelation embedding (.heap address) target ↔
      address < sourceNext ∧
        target = .pointer (embedding address) Offset.zero := by
  constructor
  · intro relation
    exact
      ⟨relation.allocated,
        ValueRelation.heap_iff.mp relation.representation⟩
  · rintro ⟨below, target_eq⟩
    exact
      ⟨ValueRelation.heap_iff.mpr target_eq, below⟩

/--
An existing value keeps the same concrete representation in every extending
world.
-/
theorem transport
    {earlier : BlockEmbedding sourceNext earlierTargetNext}
    {later : BlockEmbedding laterSourceNext laterTargetNext}
    (extension : earlier.Extends later)
    {source : SourceValue}
    {target : Value}
    (relation : EmbeddedValueRelation earlier source target) :
    EmbeddedValueRelation later source target := by
  rcases relation with ⟨representation, allocated⟩
  cases representation with
  | tagged payload fits =>
      exact
        ⟨.tagged payload fits, trivial⟩
  | heap address =>
      refine ⟨?_, Nat.lt_of_lt_of_le allocated extension.sourceBound⟩
      rw [← extension.toBlock_eq allocated]
      exact .heap address
  | uint8 value =>
      exact
        ⟨.uint8 value, trivial⟩
  | uint16 value =>
      exact
        ⟨.uint16 value, trivial⟩
  | uint32 value =>
      exact
        ⟨.uint32 value, trivial⟩
  | uint64 value =>
      exact
        ⟨.uint64 value, trivial⟩
  | usize value =>
      exact
        ⟨.usize value, trivial⟩
  | floatBits bits =>
      exact
        ⟨.floatBits bits, trivial⟩
  | float32Bits bits =>
      exact
        ⟨.float32Bits bits, trivial⟩

/-- A target value related in an embedding to an object source value (a tagged value or a heap address) is
canonical (`Scalar.CanonicalFor`) at every pointer type. -/
theorem canonicalFor_objectPointer
    {embedding : BlockEmbedding sourceNext targetNext}
    {source : SourceValue}
    {target : Value}
    (relation : EmbeddedValueRelation embedding source target)
    (isObject : CertiLean.Runtime.Value.IsObject source)
    (elementType : Clight.CType)
    (attr : Clight.Attr) :
    Scalar.CanonicalFor (.pointer elementType attr) target :=
  relation.representation.canonicalFor_objectPointer
    isObject elementType attr

end EmbeddedValueRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World indices for the direct generated-C refinement

A world records the current abstract heap frontier, the current CompCert block
frontier, the finite embedding of every allocated abstract address, and a table
that says which big number has its digits at a block.
World extension preserves all old address images while permitting target-only
or paired source/target allocation.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318

/-- Finite allocation world carried by the generated-C simulation.

`digits` is the table of digits of the execution (`DigitTable`): the runtime keeps the digits of a big number outside
the memory of the model. The contracts of a run read the table of its entry world (`MpzGhost.withMalloc`), so a claim
for every entry world holds for every table. No relation between a heap and a memory reads it
(`BlockAllocation.withDigits`). -/
structure BlockAllocation where
  sourceNext : SourceAddress
  targetNext : Block
  embedding : BlockEmbedding sourceNext targetNext
  digits : DigitTable

namespace BlockAllocation

/-- Later worlds preserve every address allocated in an earlier world. Nothing is said about the tables of digits. -/
def Extends
    (earlier later : BlockAllocation) :
    Prop :=
  earlier.embedding.Extends later.embedding

/-- Every allocation world extends itself. -/
theorem Extends.refl
    (allocation : BlockAllocation) :
    allocation.Extends allocation :=
  BlockEmbedding.Extends.refl allocation.embedding

/-- `BlockAllocation.Extends` is transitive. -/
theorem Extends.trans
    {first middle final : BlockAllocation}
    (firstToMiddle : first.Extends middle)
    (middleToFinal : middle.Extends final) :
    first.Extends final :=
  BlockEmbedding.Extends.trans firstToMiddle middleToFinal

/-- The same world with the table of digits `digits`. So one execution with one table can be followed through several
calls: take its table for the world at each call. -/
def withDigits (allocation : BlockAllocation) (digits : DigitTable) : BlockAllocation :=
  { allocation with digits }

/-- Advance only the concrete block frontier. -/
def growTarget
    (allocation : BlockAllocation) :
    BlockAllocation where
  sourceNext := allocation.sourceNext
  targetNext := FrontendHelpers.positiveSucc allocation.targetNext
  embedding := allocation.embedding.growTarget
  digits := allocation.digits

/-- Increase the concrete frontier to an explicitly supplied later block. -/
def weakenTarget
    (allocation : BlockAllocation)
    (largerTargetNext : Block)
    (bound :
      allocation.targetNext.toNat ≤ largerTargetNext.toNat) :
    BlockAllocation where
  sourceNext := allocation.sourceNext
  targetNext := largerTargetNext
  embedding := allocation.embedding.weakenTarget bound
  digits := allocation.digits

/-- Advance both frontiers and map the new source address to the fresh block. -/
def extend
    (allocation : BlockAllocation) :
    BlockAllocation where
  sourceNext := allocation.sourceNext + 1
  targetNext := FrontendHelpers.positiveSucc allocation.targetNext
  embedding := allocation.embedding.extend
  digits := allocation.digits

/-- `growTarget` gives a world that extends the original one. -/
theorem growTarget_extends
    (allocation : BlockAllocation) :
    allocation.Extends allocation.growTarget :=
  allocation.embedding.growTarget_extends

/-- `weakenTarget` with a target frontier at least as large gives a world that extends the original
one. -/
theorem weakenTarget_extends
    (allocation : BlockAllocation)
    (largerTargetNext : Block)
    (bound :
      allocation.targetNext.toNat ≤ largerTargetNext.toNat) :
    allocation.Extends (allocation.weakenTarget largerTargetNext bound) :=
  allocation.embedding.weakenTarget_extends bound

/-- `extend` gives a world that extends the original one. -/
theorem extend_extends
    (allocation : BlockAllocation) :
    allocation.Extends allocation.extend :=
  allocation.embedding.extend_extends

/-- In `allocation.extend`, the new source address `allocation.sourceNext` maps to the old target frontier
`allocation.targetNext`. -/
@[simp]
theorem extend_new
    (allocation : BlockAllocation) :
    allocation.extend.embedding allocation.sourceNext =
      allocation.targetNext :=
  allocation.embedding.extend_new

/-- Value representation indexed by a complete allocation world. -/
abbrev ValueRelation
    (allocation : BlockAllocation)
    (source : SourceValue)
    (target : Concrete.Value) :
    Prop :=
  EmbeddedValueRelation allocation.embedding source target

/-- A value related in a world is related to the same target value in every extending world. -/
theorem ValueRelation.transport
    {earlier later : BlockAllocation}
    (extension : earlier.Extends later)
    {source : SourceValue}
    {target : Concrete.Value}
    (relation : earlier.ValueRelation source target) :
    later.ValueRelation source target :=
  EmbeddedValueRelation.transport extension relation

end BlockAllocation

end CertiLean.CompCert.V318.Concrete.Runtime

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.CompCert.V318.Concrete.Runtime.taggedWord
