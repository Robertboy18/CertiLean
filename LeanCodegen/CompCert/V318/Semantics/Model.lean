/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Clight

/-!
# The abstract Clight semantic model

The interface over which the Clight semantics is stated. `LocalEnvironmentData` is the
finite, identifier-ordered local environment that mirrors CompCert's positive tree,
keeping both a lookup function and the ordered bindings that `blocks_of_env` frees on
return. `Model` collects the operations the transition relation reads from CompCert's
values, memory, composite environment, `Cop`, global environment and external-call
layers.

Over a model the module defines local and temporary environments, the local allocator
and its totality, injectivity of local blocks with the resulting duplicate-free
enumerations, and the law structures generated-code proofs rely on: assignment
separation and dereference preservation, assignment readback, casted values and
`CastIdempotenceLaws`, by-value types and `ByValueAssignmentLaws`, automatic-array
subscripts and element assignments, writable storage for locals that survives by-value
stores, and `PointerMemoryLaws`. It ends with the empty environments and their update
operations.
-/

namespace LeanCodegen.CompCert.V318.ClightSemantics

open LeanCodegen.CompCert.V318

/--
Finite local-variable environment corresponding to CompCert's positive tree.

`lookup` preserves the convenient functional interface used by expression
semantics. `elements` retains the finite identifier-ordered bindings required
by `Clight.blocks_of_env` when a function returns and frees its automatic
variables.
-/
structure LocalEnvironmentData (Block : Type) where
  lookup : Clight.Ident → Option (Block × Clight.CType)
  elements : List (Clight.Ident × (Block × Clight.CType))
  elementsOrdered :
    elements.Pairwise
      (fun left right =>
        left.1.toNat < right.1.toNat)
  elementsLookup :
    ∀ identifier binding,
      (identifier, binding) ∈ elements ↔
        lookup identifier = some binding

instance {Block : Type} :
    CoeFun (LocalEnvironmentData Block)
      (fun _ => Clight.Ident → Option (Block × Clight.CType)) where
  coe environment := environment.lookup

private def insertLocalElement
    {Block : Type}
    (identifier : Clight.Ident)
    (binding : Block × Clight.CType) :
    List (Clight.Ident × (Block × Clight.CType)) →
      List (Clight.Ident × (Block × Clight.CType))
  | [] => [(identifier, binding)]
  | entry :: entries =>
      if identifier = entry.1 then
        (identifier, binding) :: entries
      else if identifier.toNat < entry.1.toNat then
        (identifier, binding) :: entry :: entries
      else
        entry :: insertLocalElement identifier binding entries

private theorem insertLocalElement_mem_iff_of_ne
    {Block : Type}
    (identifier query : Clight.Ident)
    (binding queryBinding : Block × Clight.CType)
    (different : query ≠ identifier)
    (entries : List (Clight.Ident × (Block × Clight.CType))) :
    (query, queryBinding) ∈
        insertLocalElement identifier binding entries ↔
      (query, queryBinding) ∈ entries := by
  induction entries with
  | nil =>
      simp [insertLocalElement, different]
  | cons entry entries inductionHypothesis =>
      simp only [insertLocalElement]
      split
      · rename_i same
        have queryDifferent :
            query ≠ entry.1 := by
          intro equal
          apply different
          exact equal.trans same.symm
        have newDifferent :
            (query, queryBinding) ≠ (identifier, binding) := by
          intro equal
          exact different (congrArg Prod.fst equal)
        have oldDifferent :
            (query, queryBinding) ≠ entry := by
          intro equal
          exact queryDifferent (congrArg Prod.fst equal)
        simp [newDifferent, oldDifferent]
      · split
        · simp [different]
        · simp [inductionHypothesis]

private theorem insertLocalElement_mem_cases
    {Block : Type}
    (identifier : Clight.Ident)
    (binding : Block × Clight.CType)
    {entry : Clight.Ident × (Block × Clight.CType)}
    {entries : List (Clight.Ident × (Block × Clight.CType))}
    (member :
      entry ∈ insertLocalElement identifier binding entries) :
    entry = (identifier, binding) ∨ entry ∈ entries := by
  induction entries with
  | nil =>
      simpa [insertLocalElement] using member
  | cons head entries inductionHypothesis =>
      simp only [insertLocalElement] at member
      split at member
      · simp only [List.mem_cons] at member
        exact Or.imp_right (fun tailMember => by simp [tailMember]) member
      · split at member
        · simpa only [List.mem_cons] using member
        · simp only [List.mem_cons] at member
          rcases member with headEqual | tailMember
          · exact Or.inr (by simp [headEqual])
          · rcases inductionHypothesis tailMember with new | old
            · exact Or.inl new
            · exact Or.inr (by simp [old])

private theorem insertLocalElement_ordered
    {Block : Type}
    (identifier : Clight.Ident)
    (binding : Block × Clight.CType)
    {entries : List (Clight.Ident × (Block × Clight.CType))}
    (ordered :
      entries.Pairwise
        (fun left right =>
          left.1.toNat < right.1.toNat)) :
    (insertLocalElement identifier binding entries).Pairwise
      (fun left right =>
        left.1.toNat < right.1.toNat) := by
  induction entries with
  | nil =>
      simp [insertLocalElement]
  | cons entry entries inductionHypothesis =>
      simp only [insertLocalElement]
      have orderedParts :
          (∀ candidate ∈ entries,
              entry.1.toNat < candidate.1.toNat) ∧
            entries.Pairwise
              (fun left right =>
                left.1.toNat < right.1.toNat) := by
        simpa only [List.pairwise_cons] using ordered
      split
      · rename_i same
        have identifierEqual :
            identifier = entry.1 :=
          same
        subst identifier
        simpa only [List.pairwise_cons] using ordered
      · rename_i different
        split
        · rename_i before
          apply List.pairwise_cons.mpr
          constructor
          · intro candidate member
            simp only [List.mem_cons] at member
            rcases member with candidateEqual | tailMember
            · subst candidate
              exact before
            · exact
                Nat.lt_trans before
                  (orderedParts.1 candidate tailMember)
          · exact ordered
        · rename_i notBefore
          apply List.pairwise_cons.mpr
          constructor
          · intro candidate member
            rcases
                insertLocalElement_mem_cases
                  identifier binding member with
              new | old
            · subst candidate
              have valuesDifferent :
                  entry.1.toNat ≠ identifier.toNat := by
                intro equal
                apply different
                exact
                  (Clight.Positive.toNat_injective equal).symm
              change entry.1.toNat < identifier.toNat
              omega
            · exact orderedParts.1 candidate old
          · exact inductionHypothesis orderedParts.2

private theorem insertLocalElement_same_identifier_iff
    {Block : Type}
    (identifier : Clight.Ident)
    (binding queryBinding : Block × Clight.CType)
    {entries : List (Clight.Ident × (Block × Clight.CType))}
    (ordered :
      entries.Pairwise
        (fun left right =>
          left.1.toNat < right.1.toNat)) :
    (identifier, queryBinding) ∈
        insertLocalElement identifier binding entries ↔
      queryBinding = binding := by
  induction entries with
  | nil =>
      simp [insertLocalElement]
  | cons entry entries inductionHypothesis =>
      have orderedParts :
          (∀ candidate ∈ entries,
              entry.1.toNat < candidate.1.toNat) ∧
            entries.Pairwise
              (fun left right =>
                left.1.toNat < right.1.toNat) := by
        simpa only [List.pairwise_cons] using ordered
      simp only [insertLocalElement]
      split
      · rename_i same
        have tailAbsent :
            (identifier, queryBinding) ∉ entries := by
          intro member
          have after :=
            orderedParts.1
              (identifier, queryBinding) member
          change entry.1.toNat < identifier.toNat at after
          rw [same] at after
          omega
        simp [tailAbsent]
      · rename_i different
        split
        · rename_i before
          have headDifferent :
              identifier ≠ entry.1 :=
            different
          have tailAbsent :
              (identifier, queryBinding) ∉ entries := by
            intro member
            have after :=
              orderedParts.1
                (identifier, queryBinding) member
            change entry.1.toNat < identifier.toNat at after
            omega
          have entryDifferent :
              (identifier, queryBinding) ≠ entry := by
            intro equal
            exact headDifferent (congrArg Prod.fst equal)
          simp [entryDifferent, tailAbsent]
        · rename_i notBefore
          have headDifferent :
              identifier ≠ entry.1 :=
            different
          have entryDifferent :
              (identifier, queryBinding) ≠ entry := by
            intro equal
            exact headDifferent (congrArg Prod.fst equal)
          simp [entryDifferent,
            inductionHypothesis orderedParts.2]

/--
The semantic operations used by the Clight transition relation.

The fields correspond to operations supplied by CompCert's values, memory,
composite environment, `Cop`, global environment, and external-call layers.
-/
structure Model where
  Value : Type
  Memory : Type
  Block : Type
  Offset : Type
  Bitfield : Type
  Trace : Type
  emptyTrace : Trace
  undefined : Value
  intValue : UInt32 → Value
  floatValue : UInt64 → Value
  singleValue : UInt32 → Value
  longValue : UInt64 → Value
  pointerValue : Block → Offset → Value
  sizeValue : Int → Value
  alignValue : Int → Value
  validBlock : Memory → Block → Prop
  zeroOffset : Offset
  offsetOfInt : Int → Offset
  addOffset : Offset → Offset → Offset
  fullBitfield : Bitfield
  sizeOf : Clight.CType → Int
  alignOf : Clight.CType → Int
  unary :
    Clight.UnaryOperation → Value → Clight.CType →
      Memory → Option Value
  binary :
    Clight.BinaryOperation →
      Value → Clight.CType → Value → Clight.CType →
      Memory → Option Value
  cast : Value → Clight.CType → Clight.CType → Memory → Option Value
  boolValue : Value → Clight.CType → Memory → Option Bool
  switchArgument : Value → Clight.CType → Option Int
  dereference :
    Clight.CType → Memory → Block → Offset → Bitfield → Value → Prop
  assign :
    Clight.CType → Memory → Block → Offset → Bitfield →
      Value → Memory → Prop
  structFieldOffset :
    Clight.Ident → Clight.Ident → Option (Offset × Bitfield)
  unionFieldOffset :
    Clight.Ident → Clight.Ident → Option (Offset × Bitfield)
  findSymbol : Clight.Ident → Option Block
  findVariableInfo :
    Block → Option (Clight.GlobVar Clight.CType)
  findFunction : Value → Option Clight.Fundef
  findFunctionPointer : Block → Option Clight.Fundef
  classifyFunction :
    Clight.CType →
      Option
        (List Clight.CType × Clight.CType ×
          Clight.CallingConvention)
  externalCall :
    Clight.ExternalFunction → List Value → Memory →
      Trace → Value → Memory → Prop
  freeLocals :
    List (Block × Int × Int) → Memory → Memory → Prop
  blocksOfLocals :
    LocalEnvironmentData Block → List (Block × Int × Int)
  initialMemory : Clight.ProgramInput → Option Memory

abbrev LocalEnvironment (model : Model) :=
  LocalEnvironmentData model.Block

abbrev TempEnvironment (model : Model) :=
  Clight.Ident → Option model.Value

/--
The memory-allocation relation used by Clight function entry. Its arguments
correspond to `Mem.alloc memory 0 size = (allocatedMemory, block)`.
-/
abbrev LocalAllocator (model : Model) :=
  model.Memory → Int → model.Memory → model.Block → Prop

/--
Every local-allocation request returns a memory and fresh block. For the
concrete CompCert allocator this is immediate from the total function
`Mem.alloc`.
-/
def LocalAllocator.Total
    (model : Model)
    (allocator : LocalAllocator model) : Prop :=
  ∀ memory size,
    ∃ allocatedMemory block,
      allocator memory size allocatedMemory block

/--
Distinct Clight local identifiers are allocated at distinct memory blocks.
This is the local-environment property supplied by CompCert function entry.
-/
def LocalEnvironment.BlocksInjective
    {model : Model}
    (locals : LocalEnvironment model) : Prop :=
  ∀ {left right : Clight.Ident}
    {leftBlock rightBlock : model.Block}
    {leftType rightType : Clight.CType},
    locals left = some (leftBlock, leftType) →
    locals right = some (rightBlock, rightType) →
    leftBlock = rightBlock →
    left = right

/-- Strict identifier ordering makes the finite local enumeration duplicate-free. -/
theorem LocalEnvironment.elementsIdentifiersNodup
    {model : Model}
    (locals : LocalEnvironment model) :
    (locals.elements.map Prod.fst).Nodup := by
  have ordered := locals.elementsOrdered
  generalize elementsEquation :
      locals.elements = entries at ordered ⊢
  clear elementsEquation
  revert ordered
  induction entries with
  | nil =>
      intro ordered
      simp
  | cons entry entries inductionHypothesis =>
      intro ordered
      have orderedParts :
          (∀ candidate ∈ entries,
              entry.1.toNat < candidate.1.toNat) ∧
            entries.Pairwise
              (fun left right =>
                left.1.toNat < right.1.toNat) := by
        simpa only [List.pairwise_cons] using ordered
      simp only [List.map_cons, List.nodup_cons]
      constructor
      · intro identifierMember
        obtain ⟨candidate, candidateMember, identifierEqual⟩ :=
          List.mem_map.mp identifierMember
        have after :=
          orderedParts.1 candidate candidateMember
        rw [identifierEqual] at after
        exact Nat.lt_irrefl _ after
      · exact inductionHypothesis orderedParts.2

/--
An injective local environment enumerates each allocated block at most once.
-/
theorem LocalEnvironment.elementBlocksNodup
    {model : Model}
    (locals : LocalEnvironment model)
    (blocksInjective : locals.BlocksInjective) :
    (locals.elements.map fun entry => entry.2.1).Nodup := by
  have identifiersNodup :=
    locals.elementsIdentifiersNodup
  generalize elementsEquation :
      locals.elements = allEntries at identifiersNodup ⊢
  have subsetSelf :
      ∀ entry ∈ allEntries,
        entry ∈ locals.elements := by
    intro entry member
    rw [elementsEquation]
    exact member
  clear elementsEquation
  revert identifiersNodup subsetSelf
  induction allEntries with
  | nil =>
      intro identifiersNodup subsetSelf
      simp
  | cons entry entries inductionHypothesis =>
      intro identifiersNodup subsetSelf
      simp only [List.map_cons, List.nodup_cons] at identifiersNodup ⊢
      constructor
      · intro blockMember
        obtain ⟨candidate, candidateMember, blockEqual⟩ :=
          List.mem_map.mp blockMember
        have entryMember :
            entry ∈ locals.elements :=
          subsetSelf entry (by simp)
        have candidateAllMember :
            candidate ∈ locals.elements :=
          subsetSelf candidate (by simp [candidateMember])
        have entryLookup :
            locals entry.1 = some entry.2 :=
          (locals.elementsLookup entry.1 entry.2).mp entryMember
        have candidateLookup :
            locals candidate.1 = some candidate.2 :=
          (locals.elementsLookup candidate.1 candidate.2).mp
            candidateAllMember
        have identifiersEqual :
            entry.1 = candidate.1 :=
          blocksInjective entryLookup candidateLookup blockEqual.symm
        apply identifiersNodup.1
        exact
          List.mem_map.mpr
            ⟨candidate, candidateMember, identifiersEqual.symm⟩
      · apply inductionHypothesis
          identifiersNodup.2
        · intro candidate candidateMember
          exact subsetSelf candidate (by simp [candidateMember])

/--
A Clight assignment preserves a dereference in a different memory block.
The eventual CompCert bridge discharges this from `Mem.store_unchanged_on`.
-/
structure AssignmentSeparation (model : Model) : Prop where
  preservesOtherDereference :
    ∀ {assignedType readType : Clight.CType}
      {memory memory' : model.Memory}
      {assignedBlock readBlock : model.Block}
      {assignedOffset readOffset : model.Offset}
      {assignedBitfield readBitfield : model.Bitfield}
      {assignedValue readValue : model.Value},
      assignedBlock ≠ readBlock →
      model.assign assignedType memory assignedBlock assignedOffset
          assignedBitfield assignedValue memory' →
      model.dereference readType memory readBlock readOffset
          readBitfield readValue →
      model.dereference readType memory' readBlock readOffset
          readBitfield readValue

/--
Every value readable from one exact Clight location before a memory transition
remains readable from that location afterward.

The location is explicit so generated-code proofs can compose only the
preservation facts justified by each concrete statement.
-/
def DereferencePreservation
    (model : Model)
    (type : Clight.CType)
    (block : model.Block)
    (offset : model.Offset)
    (bitfield : model.Bitfield)
    (memory memory' : model.Memory) : Prop :=
  ∀ {value : model.Value},
    model.dereference type memory block offset bitfield value →
    model.dereference type memory' block offset bitfield value

theorem DereferencePreservation.refl
    {model : Model}
    {type : Clight.CType}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    {memory : model.Memory} :
    DereferencePreservation model type block offset bitfield memory memory :=
  fun read => read

theorem DereferencePreservation.trans
    {model : Model}
    {type : Clight.CType}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield}
    {memory memory' memory'' : model.Memory}
    (left :
      DereferencePreservation model type block offset bitfield
        memory memory')
    (right :
      DereferencePreservation model type block offset bitfield
        memory' memory'') :
    DereferencePreservation model type block offset bitfield
      memory memory'' :=
  fun read => right (left read)

/--
Every value readable from every exact Clight location before a memory
transition remains readable afterward.

This is the caller-frame property supplied by runtime and internal-call
execution theorems. Generated-code proofs can project it to the particular
stack locations they retain across a call.
-/
def MemoryPreservesDereferences
    (model : Model)
    (memory memory' : model.Memory) : Prop :=
  ∀ {type : Clight.CType}
    {block : model.Block}
    {offset : model.Offset}
    {bitfield : model.Bitfield},
    DereferencePreservation model type block offset bitfield
      memory memory'

theorem MemoryPreservesDereferences.refl
    {model : Model}
    {memory : model.Memory} :
    MemoryPreservesDereferences model memory memory :=
  fun {_type} {_block} {_offset} {_bitfield} =>
    DereferencePreservation.refl

/--
An assignment to a different block induces preservation at the selected
location.
-/
theorem AssignmentSeparation.dereferencePreservation
    {model : Model}
    (separation : AssignmentSeparation model)
    {assignedType readType : Clight.CType}
    {memory memory' : model.Memory}
    {assignedBlock readBlock : model.Block}
    {assignedOffset readOffset : model.Offset}
    {assignedBitfield readBitfield : model.Bitfield}
    {assignedValue : model.Value}
    (blocksDistinct : assignedBlock ≠ readBlock)
    (assignment :
      model.assign assignedType memory assignedBlock assignedOffset
        assignedBitfield assignedValue memory') :
    DereferencePreservation model readType readBlock readOffset readBitfield
      memory memory' :=
  fun read =>
    separation.preservesOtherDereference blocksDistinct assignment read

/--
Assigning one specific value at one specific Clight type and offset makes
that value readable from the assigned location.

This is intentionally indexed by type, value, and offset. In CompCert,
scalar values satisfying `Cop.val_casted` have this property by
`Mem.load_store_same` and `SimplLocalsproof.val_casted_load_result`, whereas a
`By_copy` aggregate is subsequently read as the destination address.
-/
def AssignmentReadbackAt
    (model : Model)
    (type : Clight.CType)
    (value : model.Value)
    (offset : model.Offset) : Prop :=
  ∀ {memory assignedMemory : model.Memory}
    {block : model.Block},
    model.assign type memory block offset
        model.fullBitfield value assignedMemory →
    model.dereference type assignedMemory block offset
        model.fullBitfield value

/--
The compatibility form used by scalar locals and parameter binding, whose
exact Clight location is offset zero.
-/
def AssignmentReadback
    (model : Model)
    (type : Clight.CType)
    (value : model.Value) : Prop :=
  AssignmentReadbackAt model type value model.zeroOffset

/--
A value is already in the canonical CompCert representation of one C type.

For the concrete CompCert model this is supplied by `Cop.val_casted`; the
corresponding upstream theorem is `Cop.cast_val_casted`. Quantifying over
memory reflects that same-type casts of an already-casted value do not depend
on the current memory state.
-/
def CastedValue
    (model : Model)
    (type : Clight.CType)
    (value : model.Value) : Prop :=
  ∀ memory,
    model.cast value type type memory = some value

theorem CastedValue.cast
    {model : Model}
    {type : Clight.CType}
    {value : model.Value}
    (casted : CastedValue model type value)
    (memory : model.Memory) :
    model.cast value type type memory = some value :=
  casted memory

/--
A successful CompCert cast produces a value canonical for its target type.

This is the model-facing form of CompCert 3.18's `Cop.cast_idempotent`: after
one cast succeeds, casting the result from the target type to itself succeeds
without changing the value.
-/
structure CastIdempotenceLaws (model : Model) : Prop where
  castIdempotent :
    ∀ {value converted : model.Value}
      {sourceType targetType : Clight.CType}
      {memory : model.Memory},
      model.cast value sourceType targetType memory = some converted →
      model.cast converted targetType targetType memory = some converted

/--
Every pointer-typed local in one Clight environment admits a concrete scalar
assignment in the current memory.

For CompCert this follows from writable access to the allocated local block
and `Mem.valid_access_store`.
-/
def PointerLocalStoreAvailable
    (model : Model)
    (locals : LocalEnvironment model)
    (memory : model.Memory) : Prop :=
  ∀ {identifier : Clight.Ident}
    {block : model.Block}
    {pointee : Clight.CType}
    {attributes : Clight.Attr}
    {value : model.Value},
    locals identifier = some (block, .pointer pointee attributes) →
    ∃ storedMemory,
      model.assign (.pointer pointee attributes)
        memory block model.zeroOffset model.fullBitfield
        value storedMemory

/--
The Clight types whose lvalues use CompCert's scalar `By_value` access mode.
-/
inductive ByValueType : Clight.CType → Prop where
  | int
      (size : Clight.IntSize)
      (signedness : Clight.Signedness)
      (attributes : Clight.Attr) :
      ByValueType (.int size signedness attributes)
  | long
      (signedness : Clight.Signedness)
      (attributes : Clight.Attr) :
      ByValueType (.long signedness attributes)
  | float
      (size : Clight.FloatSize)
      (attributes : Clight.Attr) :
      ByValueType (.float size attributes)
  | pointer
      (pointee : Clight.CType)
      (attributes : Clight.Attr) :
      ByValueType (.pointer pointee attributes)

/--
The two general CompCert facts needed after a successful scalar cast and
store.

For the concrete CompCert 3.18 model, `Cop.cast_val_is_casted` proves the
first field. `Mem.load_store_same` together with
`SimplLocalsproof.val_casted_load_result` proves the second field for every
type whose access mode is `By_value`.
-/
structure ByValueAssignmentLaws (model : Model) : Prop where
  castedAfterCast :
    ∀ {value converted : model.Value}
      {sourceType targetType : Clight.CType}
      {memory : model.Memory},
      model.cast value sourceType targetType memory = some converted →
      CastedValue model targetType converted
  byValueReadbackAt :
    ∀ {type : Clight.CType} {value : model.Value},
      ByValueType type →
      CastedValue model type value →
      ∀ offset,
        AssignmentReadbackAt model type value offset

namespace ByValueAssignmentLaws

/-- Recover the existing scalar-local readback law at offset zero. -/
theorem byValueReadback
    {model : Model}
    (laws : ByValueAssignmentLaws model)
    {type : Clight.CType}
    {value : model.Value}
    (byValue : ByValueType type)
    (casted : CastedValue model type value) :
    AssignmentReadback model type value :=
  laws.byValueReadbackAt byValue casted model.zeroOffset

end ByValueAssignmentLaws

/--
The exact offset of an element in an automatic Clight array whose local block
starts at offset zero.
-/
def automaticArrayElementOffset
    (model : Model)
    (elementType : Clight.CType)
    (index : Nat) : model.Offset :=
  model.addOffset model.zeroOffset
    (model.offsetOfInt (model.sizeOf elementType * Int.ofNat index))

/--
The CompCert facts used by the exact Clight expression generated for an
automatic-array subscript.

Array lvalues are read by reference, yielding their base pointer. CompCert's
usual arithmetic conversion then treats the array-typed operand as a pointer
for the signed-`int` index emitted by `lowerArrayInitializers`. The explicit
range premise is required because that emitter stores the index in a
`UInt32`-backed signed C integer.
-/
structure AutomaticArraySubscriptLaws
    (model : Model) : Prop where
  arrayRValue :
    ∀ {elementType : Clight.CType}
      {length : Nat}
      {attributes : Clight.Attr}
      {memory : model.Memory}
      {block : model.Block},
      model.dereference
        (.array elementType (Int.ofNat length) attributes)
        memory block model.zeroOffset model.fullBitfield
        (model.pointerValue block model.zeroOffset)
  signedIntAddition :
    ∀ (memory : model.Memory)
      (block : model.Block)
      (elementType : Clight.CType)
      (length : Nat)
      (attributes : Clight.Attr)
      (index : Nat),
      index < 2 ^ 31 →
      model.binary .add
          (model.pointerValue block model.zeroOffset)
          (.array elementType (Int.ofNat length) attributes)
          (model.intValue (UInt32.ofNat index))
          (.int .i32 .signed Clight.noAttr)
          memory =
        some
          (model.pointerValue block
            (automaticArrayElementOffset model elementType index))

/--
The CompCert memory facts needed to initialize an automatic array one scalar
element at a time.

Readback is inherited from `ByValueAssignmentLaws`. The additional field is
the same-block counterpart of `AssignmentSeparation`: a full-width by-value
store to one array index preserves a read at every distinct index. In the
concrete CompCert model this follows from `Mem.load_store_other` after
expanding the two scaled element offsets.
-/
structure AutomaticArrayElementAssignmentLaws
    (model : Model) : Prop extends ByValueAssignmentLaws model where
  preservesOtherElement :
    ∀ {elementType : Clight.CType}
      {memory memory' : model.Memory}
      {block : model.Block}
      {assignedIndex readIndex : Nat}
      {assignedValue readValue : model.Value},
      ByValueType elementType →
      assignedIndex < 2 ^ 31 →
      readIndex < 2 ^ 31 →
      assignedIndex ≠ readIndex →
      model.assign elementType memory block
          (automaticArrayElementOffset model elementType assignedIndex)
          model.fullBitfield assignedValue memory' →
      model.dereference elementType memory block
          (automaticArrayElementOffset model elementType readIndex)
          model.fullBitfield readValue →
      model.dereference elementType memory' block
          (automaticArrayElementOffset model elementType readIndex)
          model.fullBitfield readValue

/--
Writable storage retained for generated Clight locals.

The scalar field covers ordinary locals at offset zero. The array field covers
every in-bounds element of an exact nonnegative automatic array whose emitted
signed-`int` subscript is representable. Keeping both facts in the invariant
carried through runtime calls lets generated block-local initializers execute
without adding a closure-specific memory side channel.
-/
structure ByValueLocalStoreAvailable
    (model : Model)
    (locals : LocalEnvironment model)
    (memory : model.Memory) : Prop where
  scalar :
    ∀ {identifier : Clight.Ident}
      {block : model.Block}
      {type : Clight.CType}
      {value : model.Value},
      ByValueType type →
      locals identifier = some (block, type) →
      ∃ storedMemory,
        model.assign type memory block model.zeroOffset
          model.fullBitfield value storedMemory
  arrayElement :
    ∀ {identifier : Clight.Ident}
      {block : model.Block}
      {elementType : Clight.CType}
      {length : Nat}
      {attributes : Clight.Attr}
      {index : Nat}
      {value : model.Value},
      ByValueType elementType →
      locals identifier =
        some (block, .array elementType (Int.ofNat length) attributes) →
      index < length →
      index < 2 ^ 31 →
      ∃ storedMemory,
        model.assign elementType memory block
          (automaticArrayElementOffset model elementType index)
          model.fullBitfield value storedMemory

/--
Compatibility coercion for existing scalar-local execution proofs.
-/
instance :
    CoeFun (ByValueLocalStoreAvailable model locals memory)
      (fun _ =>
        ∀ {identifier : Clight.Ident}
          {block : model.Block}
          {type : Clight.CType}
          {value : model.Value},
          ByValueType type →
          locals identifier = some (block, type) →
          ∃ storedMemory,
            model.assign type memory block model.zeroOffset
              model.fullBitfield value storedMemory) where
  coe available := available.scalar

/--
One successful by-value scalar assignment preserves writable storage for
every scalar local and automatic-array element in the same environment.
-/
def ByValueLocalStorePreservation
    (model : Model) : Prop :=
  ∀ {locals : LocalEnvironment model}
    {memory memory' : model.Memory}
    {assignedType : Clight.CType}
    {assignedBlock : model.Block}
    {assignedOffset : model.Offset}
    {assignedValue : model.Value},
    ByValueType assignedType →
    ByValueLocalStoreAvailable model locals memory →
    model.assign assignedType memory assignedBlock assignedOffset
        model.fullBitfield assignedValue memory' →
    ByValueLocalStoreAvailable model locals memory'

/--
The pointer-specific CompCert memory facts used by generated boxed-argument
unpacking.

These fields match the independently checked Rocq lemmas for pointer
canonicality, same-type casts, scalar-local readback, and preservation of a
pointer read across a full-width store to a different block.
-/
structure PointerMemoryLaws (model : Model) : Prop where
  pointerCasted :
    ∀ (pointee : Clight.CType) (attributes : Clight.Attr)
      (block : model.Block) (offset : model.Offset),
      CastedValue model (.pointer pointee attributes)
        (model.pointerValue block offset)
  pointerAssignmentReadback :
    ∀ (pointee : Clight.CType) (attributes : Clight.Attr)
      (block : model.Block) (offset : model.Offset),
      AssignmentReadback model (.pointer pointee attributes)
        (model.pointerValue block offset)
  pointerAssignmentPreservesOtherPointer :
    ∀ {assignedPointee readPointee : Clight.CType}
      {assignedAttribute readAttribute : Clight.Attr}
      {memory memory' : model.Memory}
      {assignedBlock readBlock : model.Block}
      {assignedOffset readOffset : model.Offset}
      {assignedValue readValue : model.Value},
      assignedBlock ≠ readBlock →
      model.assign (.pointer assignedPointee assignedAttribute)
          memory assignedBlock assignedOffset model.fullBitfield
          assignedValue memory' →
      model.dereference (.pointer readPointee readAttribute)
          memory readBlock readOffset model.fullBitfield readValue →
      model.dereference (.pointer readPointee readAttribute)
          memory' readBlock readOffset model.fullBitfield readValue
  pointerAssignmentPreservesLocalStoreAvailability :
    ∀ {locals : LocalEnvironment model}
      {memory memory' : model.Memory}
      {assignedPointee : Clight.CType}
      {assignedAttribute : Clight.Attr}
      {assignedBlock : model.Block}
      {assignedOffset : model.Offset}
      {assignedValue : model.Value},
      PointerLocalStoreAvailable model locals memory →
      model.assign (.pointer assignedPointee assignedAttribute)
          memory assignedBlock assignedOffset model.fullBitfield
          assignedValue memory' →
      PointerLocalStoreAvailable model locals memory'

def emptyLocalEnvironment (model : Model) :
    LocalEnvironment model :=
  {
    lookup := fun _ => none
    elements := []
    elementsOrdered := by
      simp
    elementsLookup := by
      intro identifier binding
      simp
  }

def emptyTempEnvironment (model : Model) :
    TempEnvironment model :=
  fun _ => none

def LocalEnvironment.set
    {model : Model}
    (environment : LocalEnvironment model)
    (identifier : Clight.Ident)
    (binding : model.Block × Clight.CType) :
    LocalEnvironment model :=
  {
    lookup := fun query =>
      if query = identifier then some binding else environment query
    elements :=
      insertLocalElement identifier binding environment.elements
    elementsOrdered :=
      insertLocalElement_ordered identifier binding
        environment.elementsOrdered
    elementsLookup := by
      intro query queryBinding
      by_cases same : query = identifier
      · subst query
        rw [insertLocalElement_same_identifier_iff
          identifier binding queryBinding
          environment.elementsOrdered]
        simp only [ite_eq_left, Option.some.injEq]
        exact eq_comm
      · rw [insertLocalElement_mem_iff_of_ne
          identifier query binding queryBinding same]
        rw [environment.elementsLookup]
        simp [same]
  }

def TempEnvironment.set
    {model : Model}
    (environment : TempEnvironment model)
    (identifier : Clight.Ident)
    (value : model.Value) :
    TempEnvironment model :=
  fun query =>
    if query = identifier then some value else environment query

end LeanCodegen.CompCert.V318.ClightSemantics
