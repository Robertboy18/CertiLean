/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Inline

/-!
# Concrete reference counting

The `m_rc` field of a concrete object (`DecRef.CountAt`) with its store and read facts, and
`lean_is_exclusive` executed on the concrete model refining the runtime's machine
reference-count model.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.CtorReleaseHeaderClight
open LeanCodegen.EmitC.ScalarClight (signedIntType)

/-- The `m_rc` field of the object at `block` and `offset` holds `rc`. -/
def CountAt (memory : Memory.State) (block : Block) (offset : Offset) (rc : Int32) : Prop :=
  memory.load .int32 block (Int.ofNat offset.toNat) = some (.int rc.toUInt32)

/-- Storing `rc` into the field leaves the field holding `rc`. -/
theorem CountAt.of_store {memory memory' : Memory.State} {block : Block} {offset : Offset}
    {rc : Int32}
    (stored :
      memory.store .int32 block (Int.ofNat offset.toNat) (.int rc.toUInt32) = some memory') :
    CountAt memory' block offset rc := by
  have canonical : Scalar.CanonicalFor signedIntType (Value.int rc.toUInt32) := rfl
  unfold CountAt
  rw [Memory.State.load_store_same stored,
    Memory.decode_encode_of_canonical (type := signedIntType) (chunk := .int32) rfl canonical]

/-- Two reads of the `m_rc` field at the same place give the same count. -/
theorem CountAt.unique {memory : Memory.State} {block : Block} {offset : Offset}
    {rc rc' : Int32}
    (first : CountAt memory block offset rc)
    (second : CountAt memory block offset rc') :
    rc = rc' := by
  have values := first.symm.trans second
  simp only [Option.some.injEq, Value.int.injEq] at values
  cases rc
  cases rc'
  simp_all

/-- A writable field can be stored to. -/
theorem store_some {memory : Memory.State} {block : Block} {offset : Int} (value : Value)
    (writable : memory.validAccess .int32 block offset .writable = true) :
    ∃ memory', memory.store .int32 block offset value = some memory' := by
  simp [Memory.State.store, writable]

section Resolution

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/-- Resolve an internal helper of the program from empty locals. -/
def internalResolution {identifier : Clight.Ident} {function : Clight.Function}
    (memory : Memory.State)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (member : (identifier, .function (.internal function)) ∈ program.input.definitions) :
    InternalFunctionExecution.Resolution (clightModel program runtime)
      (ClightSemantics.emptyLocalEnvironment _) memory identifier
      (ClightSemantics.functionType function) function :=
  let resolution :=
    (Laws.globalEnvironment program runtime memory).resolveFunctionMember namesNodup member
      (ClightSemantics.emptyLocalEnvironment _) rfl
  { block := resolution.block
    value := resolution.value
    localAbsent := resolution.localAbsent
    symbol := resolution.symbol
    dereference := resolution.dereference
    findFunction := resolution.findFunction }

end Resolution

end LeanCodegen.CompCert.V318.Concrete.Runtime.DecRef

/-!
## `lean_is_exclusive` on the concrete model refines the runtime's count model

`IsSharedHeaderClight` pins the CompCert 3.18 Clight of Lean 4.35's `lean_internal_get_rc`,
`lean_is_st` and `lean_is_exclusive`, and `IsExclusiveConcreteExecution.Execution` packages the
two paths of `lean_is_exclusive`. This module builds that execution on the concrete LP64 model
(`clightModel` under `function_entry2`) for an object whose `m_rc` field holds `rc`: the body
returns the `_Bool` `RcModel.isExclusive rc`, and, when the field encodes a `RefCount`, that is
`RefCount.isExclusive`. These bodies only read the count, on every path. Conversely,
`Execution.result_eq` shows that every such execution returns that value, and `lp64Program` is a
concrete program with the `Slice` this module assumes.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.IsExclusive

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.IsSharedHeaderClight

/-- The checked layout of the pinned `lean_object` header of the exclusivity slice. -/
def objectLayout (ids : Identifiers) : Composite where
  kind := .struct
  members := (objectComposite ids).members
  attr := Clight.noAttr
  size := 8
  alignment := 4
  rank := 0

/--
What a concrete program must provide for the exact body of `lean_is_exclusive` to run: the
bodies of `lean_internal_get_rc` and `lean_is_st` under uniquely named definitions, the checked
`lean_object` layout, and the identifier separations that hold in the LP64 context.
-/
structure Slice (program : CheckedProgram) (ids : Identifiers) : Prop where
  getRcMember :
    (ids.getRc, .function (.internal (getRcFunction ids))) ∈ program.input.definitions
  isStMember :
    (ids.isSt, .function (.internal (isStFunction ids))) ∈ program.input.definitions
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  objectLayout : program.composites ids.objectComposite = some (objectLayout ids)
  objectParameter_ne_callTemporary : ids.objectParameter ≠ ids.callTemporary
  objectParameter_ne_secondCallTemporary : ids.objectParameter ≠ ids.secondCallTemporary

section Execution

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ids : Identifiers}

/-- The `m_rc` member sits at offset zero of the checked layout. -/
theorem Slice.fieldOffset (slice : Slice program ids) :
    (clightModel program runtime).structFieldOffset ids.objectComposite
      ids.referenceCountField = some ((Offset.zero : Offset), .full) := by
  show FieldLayout.structFieldOffset program.composites _ _ = _
  simp [FieldLayout.structFieldOffset, slice.objectLayout, IsExclusive.objectLayout,
    Concrete.fieldOffset,
    fieldOffsetFrom, objectComposite, memberName, layoutField, signedIntType, bitAlignmentOf,
    Concrete.alignOf, alignAttribute, Clight.noAttr, align]
  rfl

/--
For every Boolean `b` and memory `memory`, the truth value of `Scalar.valueOfBool b` at `boolType`
is `b`.
-/
theorem boolValue_valueOfBool (b : Bool) (memory : Memory.State) :
    (clightModel program runtime).boolValue (Scalar.valueOfBool b) boolType memory =
      some b := by
  cases b <;> rfl

/--
For every Boolean `b` and memory `memory`, casting `Scalar.valueOfBool b` from `signedIntType` to
`boolType` gives `Scalar.valueOfBool b`.
-/
theorem castBool_valueOfBool (b : Bool) (memory : Memory.State) :
    (clightModel program runtime).cast (Scalar.valueOfBool b) signedIntType boolType memory =
      some (Scalar.valueOfBool b) := by
  cases b <;> rfl

/--
For every `rc : Int32`, the 32-bit equality test `Word32.equal rc.toUInt32 (UInt32.ofNat 1)` is
`rc == 1`.
-/
theorem equal_one (rc : Int32) :
    Word32.equal rc.toUInt32 (UInt32.ofNat 1) = (rc == 1) := by
  simp only [Word32.equal, FixedWidth.equal]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro e; exact Int32.toBitVec_inj.mp e
  · intro e; subst e; rfl

variable {memory : Memory.State} {block : Block} {offset : Offset} {rc : Int32}

/-- The read `o->m_rc` of the field. -/
def countRead (slice : Slice program ids) (count : DecRef.CountAt memory block offset rc)
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)} :
    IsSharedExecution.ReferenceCountReadExecution (clightModel program runtime) ids locals temps
      memory (.pointer block offset) (.int rc.toUInt32) where
  objectBlock := block
  objectOffset := offset
  fieldDelta := Offset.zero
  fieldBitfield := .full
  objectValue_eq := rfl
  objectByReference := rfl
  fieldOffset := slice.fieldOffset
  fieldLoad := by
    show memory.loadPointer .int32 block (Offset.add offset Offset.zero) = _
    rw [Memory.State.loadPointer_eq, Offset.add_zero]
    exact count

/-- The exact body of `lean_internal_get_rc` returns the count. -/
def getRcBody (slice : Slice program ids) (count : DecRef.CountAt memory block offset rc) :
    IsSharedExecution.GetRcBodyExecution (clightModel program runtime)
      (Clight2FunctionEntry program runtime) ids (.pointer block offset)
      (.int rc.toUInt32) (.int rc.toUInt32) memory where
  locals := ClightSemantics.emptyLocalEnvironment _
  temps :=
    (ClightSemantics.emptyTempEnvironment _).set ids.objectParameter
      (Value.pointer block offset)
  entry := by
    refine .intro ?_ ?_ ?_ (.nil _ _) ?_
    · simp [getRcFunction]
    · simp [getRcFunction]
    · simp [getRcFunction]
    · rfl
  objectParameter := by simp [ClightSemantics.TempEnvironment.set]
  referenceCount := countRead slice count
  returnCast := rfl
  freeLocals := rfl

/-- The call statement `lean_internal_get_rc(o)` with the object parameter in scope. -/
def getRcCallFrame (slice : Slice program ids) (memory : Memory.State) (objectValue : Value)
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (parameter : temps ids.objectParameter = some objectValue)
    (cast :
      (clightModel program runtime).cast objectValue (objectPointerType ids)
        (objectPointerType ids) memory = some objectValue) :
    IsExclusiveConcreteExecution.GetRcCallFrame (clightModel program runtime) ids
      (ClightSemantics.emptyLocalEnvironment _) temps memory objectValue where
  objectParameter := parameter
  argumentCast := cast
  classifyGetRc := rfl
  getRcResolution := DecRef.internalResolution memory slice.namesNodup slice.getRcMember

/-- The exact body of `lean_is_st` returns the `_Bool` `RcModel.isSt rc`. -/
def isStExecution (slice : Slice program ids) (count : DecRef.CountAt memory block offset rc) :
    IsExclusiveConcreteExecution.IsStExecution (clightModel program runtime)
      (Clight2FunctionEntry program runtime) ids (.pointer block offset)
      (Scalar.valueOfBool (LeanCodegen.Runtime.RcModel.isSt rc)) memory where
  referenceCountValue := .int rc.toUInt32
  countValue := .int rc.toUInt32
  comparisonValue := Scalar.valueOfBool (LeanCodegen.Runtime.RcModel.isSt rc)
  frame :=
    { locals := ClightSemantics.emptyLocalEnvironment _
      temps :=
        (ClightSemantics.createUndefinedTemps _ (isStFunction ids).temporaries).set
          ids.objectParameter (Value.pointer block offset)
      entry := by
        refine .intro ?_ ?_ ?_ (.nil _ _) ?_
        · simp [isStFunction]
        · simp [isStFunction]
        · simp [isStFunction, slice.objectParameter_ne_callTemporary]
        · rfl
      count :=
        getRcCallFrame slice memory (Value.pointer block offset)
          (by simp [ClightSemantics.TempEnvironment.set] <;> rfl) rfl
      comparison := rfl
      returnCast := castBool_valueOfBool _ memory
      freeLocals := rfl }
  getRc := getRcBody slice count

/-- Entry, the `lean_is_st` call and its branch test, whose outcome is `RcModel.isSt rc`. -/
def prefixFrame (slice : Slice program ids) (rc : Int32) (decision : Bool)
    (hdecision : LeanCodegen.Runtime.RcModel.isSt rc = decision) :
    IsExclusiveConcreteExecution.PrefixFrame (clightModel program runtime)
      (Clight2FunctionEntry program runtime) ids (.pointer block offset)
      (Scalar.valueOfBool (LeanCodegen.Runtime.RcModel.isSt rc)) decision memory where
  locals := ClightSemantics.emptyLocalEnvironment _
  temps :=
    (ClightSemantics.createUndefinedTemps _ (isExclusiveFunction ids).temporaries).set
      ids.objectParameter (Value.pointer block offset)
  entry := by
    refine .intro ?_ ?_ ?_ (.nil _ _) ?_
    · simp [isExclusiveFunction]
    · simp [isExclusiveFunction]
    · simp [isExclusiveFunction, slice.objectParameter_ne_callTemporary,
        slice.objectParameter_ne_secondCallTemporary]
    · rfl
  objectParameter := by simp [ClightSemantics.TempEnvironment.set] <;> rfl
  secondCallTemporary_ne_objectParameter := Ne.symm slice.objectParameter_ne_secondCallTemporary
  argumentCast := rfl
  classifyIsSt := rfl
  isStResolution := DecRef.internalResolution memory slice.namesNodup slice.isStMember
  condition := by
    rw [← hdecision]
    exact boolValue_valueOfBool _ memory

/--
The exact body of `lean_is_exclusive` on an object whose field holds `rc` returns the `_Bool`
`RcModel.isExclusive rc`.
-/
theorem execution (slice : Slice program ids) (count : DecRef.CountAt memory block offset rc) :
    Nonempty
      (IsExclusiveConcreteExecution.Execution (clightModel program runtime)
        (Clight2FunctionEntry program runtime) ids (.pointer block offset)
        (Scalar.valueOfBool (LeanCodegen.Runtime.RcModel.isExclusive rc)) memory) := by
  cases hst : LeanCodegen.Runtime.RcModel.isSt rc
  · have hresult :
        LeanCodegen.Runtime.RcModel.isExclusive rc = false := by
      simp only [LeanCodegen.Runtime.RcModel.isExclusive, hst, Bool.false_eq_true, ↓reduceIte]
    rw [hresult]
    exact ⟨.nonpositive
      { common := prefixFrame slice rc false hst
        returnCast := rfl
        freeLocals := rfl }
      (isStExecution slice count)⟩
  · have hresult :
        LeanCodegen.Runtime.RcModel.isExclusive rc = (rc == 1) := by
      simp only [LeanCodegen.Runtime.RcModel.isExclusive, hst, ↓reduceIte]
    rw [hresult]
    exact ⟨.positive
      (countValue := .int rc.toUInt32)
      (comparisonValue := Scalar.valueOfBool (rc == 1))
      { common := prefixFrame slice rc true hst
        count :=
          getRcCallFrame slice memory (Value.pointer block offset)
            (by
              simp [prefixFrame, ClightSemantics.TempEnvironment.set,
                slice.objectParameter_ne_secondCallTemporary] <;> rfl)
            rfl
        comparison := by
          rw [← equal_one]
          rfl
        returnCast := castBool_valueOfBool _ memory
        freeLocals := rfl }
      (isStExecution slice count) (getRcBody slice count)⟩

/--
On an object whose field encodes the logical count `references`, the exact body of
`lean_is_exclusive` returns `RefCount.isExclusive references`.
-/
theorem refinesRefCount (slice : Slice program ids)
    {references : LeanCodegen.Runtime.RefCount} (encodes : references.Encodes rc)
    (count : DecRef.CountAt memory block offset rc) :
    Nonempty
      (IsExclusiveConcreteExecution.Execution (clightModel program runtime)
        (Clight2FunctionEntry program runtime) ids (.pointer block offset)
        (Scalar.valueOfBool references.isExclusive) memory) := by
  rw [encodes.isExclusive]
  exact execution slice count

end Execution

section Inversion

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ids : Identifiers}
variable {memory : Memory.State} {block : Block} {offset : Offset} {rc : Int32}

end Inversion

/-! ### A program with the slice -/

/-- The LP64 context's identifiers of the exclusivity slice. -/
def lp64Identifiers : Identifiers where
  objectComposite := LP64ClightContext.sourceIdentifier "__is_shared_lean_object"
  referenceCountField := LP64ClightContext.sourceIdentifier "m_rc"
  scalarSizeField := LP64ClightContext.sourceIdentifier "m_cs_sz"
  otherField := LP64ClightContext.sourceIdentifier "m_other"
  tagField := LP64ClightContext.sourceIdentifier "m_tag"
  objectParameter := LP64ClightContext.sourceIdentifier "o"
  getRc := LP64ClightContext.sourceIdentifier "lean_internal_get_rc"
  isSt := LP64ClightContext.sourceIdentifier "lean_is_st"
  isExclusive := LP64ClightContext.sourceIdentifier "lean_is_exclusive"
  callTemporary := LP64ClightContext.freshIdentifier 0
  secondCallTemporary := LP64ClightContext.freshIdentifier 1

/--
A program with the `lean_object` header and the bodies of `lean_internal_get_rc`, `lean_is_st`
and `lean_is_exclusive`, under the LP64 identifiers.
-/
def lp64Program : CheckedProgram where
  input :=
    { compositeTypes := [objectComposite lp64Identifiers]
      definitions := definitions lp64Identifiers
      publicNames := [lp64Identifiers.isExclusive]
      main := lp64Identifiers.isExclusive }
  composites :=
    CompositeEnvironment.set CompositeEnvironment.empty lp64Identifiers.objectComposite
      (objectLayout lp64Identifiers)
  compositeCheck := by
    rw [buildCompositeEnvironment, addCompositeDefinitions]
    rw [show compositeOfDefinition CompositeEnvironment.empty (objectComposite lp64Identifiers) =
      .ok (objectLayout lp64Identifiers) from rfl]
    rfl

/-- `lp64Program` has the slice. -/
theorem lp64Slice : Slice lp64Program lp64Identifiers where
  getRcMember := .head _
  isStMember := .tail _ (.head _)
  namesNodup := by
    simp [lp64Program, definitions, lp64Identifiers,
      LP64ClightContext.sourceIdentifier_injective.eq_iff]
  objectLayout := by simp [lp64Program, CompositeEnvironment.set]
  objectParameter_ne_callTemporary := LP64ClightContext.sourceIdentifier_ne_freshIdentifier _ _
  objectParameter_ne_secondCallTemporary :=
    LP64ClightContext.sourceIdentifier_ne_freshIdentifier _ _

/-- `refinesRefCount` for `lp64Program`, under any external-call interface. -/
theorem lp64_refinesRefCount (runtime : Runtime.Interface) {memory : Memory.State} {block : Block}
    {offset : Offset} {rc : Int32} {references : LeanCodegen.Runtime.RefCount}
    (encodes : references.Encodes rc) (count : DecRef.CountAt memory block offset rc) :
    Nonempty
      (IsExclusiveConcreteExecution.Execution (clightModel lp64Program runtime)
        (Clight2FunctionEntry lp64Program runtime) lp64Identifiers (.pointer block offset)
        (Scalar.valueOfBool references.isExclusive) memory) :=
  refinesRefCount lp64Slice encodes count

end LeanCodegen.CompCert.V318.Concrete.Runtime.IsExclusive
