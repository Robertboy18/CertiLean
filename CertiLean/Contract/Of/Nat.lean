/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Nat.Compare
public import CertiLean.Runtime.Header.OfNat

/-!
# `lean_uintN_of_nat`, `lean_intN_of_nat` and `lean_intN_of_int` on the concrete model under the
contract

The Clight1 `lean_uint8_of_nat`, `lean_uint16_of_nat`, `lean_uint32_of_nat`, `lean_uint64_of_nat`
and `lean_usize_of_nat` of `Runtime/Header/OfNat.lean` (lean.h:2252, :2290, :2327, :2365, :2443)
in the concrete model `clightModel program runtime`, where `runtime` includes the adapted
`lean_is_scalar` (`IsScalarRuntimeLayer.Includes`) and the contract of `lean_unbox`
(`unboxEntry`, `ContractLayer.Includes`). Every theorem is stated at every kind
(`Source.ScalarKind`), on the tagged `Nat` `n` with `n < 2 ^ 63` (`smallNatBound lean64`, the
domain of the source step `Source.Model.Prim.uintOfNat`); the big branch, which calls
`lean_uintN_of_big_nat` on a `Nat` of `2 ^ 63` or more, is not modeled.

* `Slice program ids`: the program facts the unsigned bodies need: distinct definition names,
  `ids.isScalar` the adapted external `lean_is_scalar`, `ids.unbox` the header's
  external or internal `lean_unbox`, neither of them the parameter. `IntSlice program ids` adds to
  `Slice` the variable `res` of `lean_intN_of_nat` (`ids.intResult`), which is
  neither of them nor the parameter. `slice_slicesProgram`: a concrete program with both slices,
  which defines the ten functions.
* `ofNat_casts`: the casts of the scalar branch and the return cast compute the word of the
  kind, `n` modulo its width (`resultValue`, related to the source result by
  `resultValue_related`).
* `ofNat_callReturn`: the call of `lean_uintN_of_nat` on the tagged word of `n` returns
  `resultValue kind n` to every caller frame.
* `clightCallRunAt`: **the call refines the source step** `Source.Model.Prim.uintOfNat` of
  `UInt8.ofNat`, …, `USize.ofNat` (`ClightCallRunAt good` under every invariant `good` that a
  call keeping the state and every existing block keeps, such as `MpzTied` at a ghost with the
  frame law (`MpzTied.of_preservesExistingBlocks`)), and, at
  `signed = true`, of `Int8.ofNat`, …, `ISize.ofNat` over `lean_intN_of_nat`
  (`callRunAt_of_callReturn`).
* `callRunAt_of_tagged`: the run of a step on a tagged argument that keeps the state, under every
  invariant of the world, the source state and the memory that the call keeps (`ClightCallRunAt`),
  such as `MpzTied` at a ghost with the frame law.
* `intOfNat_casts`, `intOfNat_callReturn`: the casts and the call return for the Clight1
  `lean_int8_of_nat`, `lean_int16_of_nat`, `lean_int32_of_nat`, `lean_int64_of_nat` and
  `lean_isize_of_nat` (lean.h:2512, :2653, :2793, :2933, :3075) and the source step of
  `Int8.ofNat`, …, `ISize.ofNat` (`Source.Model.Prim.uintOfNat` at `signed := true`): the cast
  of the unboxed word to `intN_t`, stored in the variable `res` and read back, then cast to
  `uintN_t`, is the word of the kind, `n` modulo its width.
* `callsRefineAt_prim`: on the call route, the typed calls of the modeled
  externs refine under every such invariant over
  `functions selected ids signed`, which maps the names whose
  canonical name is the `ofNat` extern of signedness `signed` of a kind of `selected` to its
  Clight1 function; at `signed = false` it takes the unsigned premises only (`Slice`, the
  unsigned names undeclared).
* `ofInt_callReturn`, `ofIntCallRunAt`, `callsRefineAt_ofInt` (section `lean_intN_of_int`): the
  same for the Clight1 `lean_int8_of_int`,
  `lean_int16_of_int`, `lean_int32_of_int`, `lean_int64_of_int` and `lean_isize_of_int`
  (lean.h:2500, :2641, :2781, :2921, :3063) and the source step `Source.Model.Prim.intOfInt` of
  `Int8.ofInt`, …, `ISize.ofInt` on a small `Int` `i` (`IntSmall i`, a tagged payload): the scalar
  branch calls the Clight1 `lean_scalar_to_int64` (lean.h:1961,
  `NatComparison.scalarToInt64_callReturn`), which returns `i` as an `int64_t`, and the casts
  through `res` give the word of `i` modulo `2 ^ 64` narrowed to the kind (`ofInt_casts`).
  `OfIntSlice program ids scalarToInt64`: the facts these bodies need, those of `Slice`,
  `scalarToInt64` the Clight1 `lean_scalar_to_int64` and `ids.intResult` distinct from the
  identifiers the body reads; `ofIntSlice_ofIntSlicesProgram`: a concrete program with that slice,
  which defines the five functions and `lean_scalar_to_int64`. The big branch, which calls
  `lean_intN_of_big_int` on an MPZ object, is not modeled.

These are compiler IR → C refinement results (operational refinement): some run of the call returns the related
result. For the external `lean_unbox` the proof uses the registry contract. For the inline header
it runs the Clight body and carries the caller's locals across that call.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.OfNatClight (clight1OfNatFunction clight1IntOfNatFunction Identifiers)

/-- The function of `OfNatClight` of a kind. -/
def clightKind : Source.ScalarKind → OfNatClight.Kind
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64
  | .usize => .usize

/-- The concrete value of the word of kind `kind` of `n`: an `int` for the kinds of at most 32
bits (zero-extended), a `long` for `uint64_t` and `size_t`. -/
def resultValue : Source.ScalarKind → Nat → Value
  | .uint8, n => .int (UInt8.ofNat n).toUInt32
  | .uint16, n => .int (UInt16.ofNat n).toUInt32
  | .uint32, n => .int (UInt32.ofNat n)
  | .uint64, n => .long (UInt64.ofNat n)
  | .usize, n => .long (UInt64.ofNat n)

/-- `resultValue kind n` represents the source result `kind.ofNatWord n` in every world. -/
theorem resultValue_related (allocation : BlockAllocation) (kind : Source.ScalarKind) (n : Nat) :
    allocation.ValueRelation (.scalar (kind.scalar (kind.ofNatWord n))) (resultValue kind n) := by
  cases kind
  · exact ⟨.uint8 _, trivial⟩
  · exact ⟨.uint16 _, trivial⟩
  · exact ⟨.uint32 _, trivial⟩
  · exact ⟨.uint64 _, trivial⟩
  · exact ⟨.usize _, trivial⟩

/-- `lean_unbox` on the tagged word of `n < 2 ^ 63` (the contract's `w >>> 1`) is `n`. -/
theorem taggedWord_shiftRight {n : Nat} (small : n < 2 ^ 63) :
    taggedWord n >>> 1 = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have one : (1 : UInt64).toNat % 64 = 1 := rfl
  simp only [taggedWord, UInt64.toNat_ofNat', one]
  omega

/-- The `(int16_t)` cast of `lean_int16_of_nat` (lean.h:2653) followed by the return cast to
`uint16_t` keeps the low 16 bits. -/
theorem cast_i16_unsigned_signed (a : UInt32) :
    Word32.cast .i16 .unsigned (Word32.cast .i16 .signed a) = a.toUInt16.toUInt32 := by
  apply UInt32.toNat_inj.mp
  simp only [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend, FixedWidth.signExtend,
    UInt32.toNat_ofBitVec, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_signExtend, UInt32.toNat_toUInt16, UInt16.toNat_toUInt32,
    UInt32.toNat_toBitVec]
  split <;> omega

/-- The `(int8_t)` cast of `lean_int8_of_nat` (lean.h:2512) followed by the return cast to
`uint8_t` keeps the low 8 bits. -/
theorem cast_i8_unsigned_signed (a : UInt32) :
    Word32.cast .i8 .unsigned (Word32.cast .i8 .signed a) = a.toUInt8.toUInt32 := by
  apply UInt32.toNat_inj.mp
  simp only [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend, FixedWidth.signExtend,
    UInt32.toNat_ofBitVec, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_signExtend, UInt32.toNat_toUInt8, UInt8.toNat_toUInt32,
    UInt32.toNat_toBitVec]
  split <;> omega

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/-- The casts of the scalar branch of `lean_uintN_of_nat` and its return cast on the unboxed word
`UInt64.ofNat n` give `resultValue kind n`, at every kind. -/
theorem ofNat_casts (program : CheckedProgram) (runtime : Runtime.Interface)
    (memory : Memory.State) (kind : Source.ScalarKind) (n : Nat) :
    ∃ converted : Value,
      OfNatClight.ScalarCasts (clightModel program runtime) (clightKind kind) memory
          (.long (UInt64.ofNat n)) converted ∧
        (clightModel program runtime).cast converted (clightKind kind).width.operationType
            (clightKind kind).width.type memory =
          some (resultValue kind n) := by
  cases kind
  · refine ⟨_, ⟨_, rfl, rfl⟩, ?_⟩
    have low : Word32.cast .i8 .unsigned (Word64.toInt .i8 .unsigned (UInt64.ofNat n)) =
        (UInt8.ofNat n).toUInt32 := by
      rw [CertiLean.Tactic.Header.UInt32.cast_i8_unsigned,
        CertiLean.Tactic.Header.UInt64.toInt_i8_unsigned]
      apply UInt32.toNat_inj.mp
      simp
    exact congrArg (fun word => some (Value.int word)) low
  · refine ⟨_, ⟨_, rfl, rfl⟩, ?_⟩
    have low : Word32.cast .i16 .unsigned (Word64.toInt .i16 .unsigned (UInt64.ofNat n)) =
        (UInt16.ofNat n).toUInt32 := by
      rw [CertiLean.Tactic.Header.UInt32.cast_i16_unsigned,
        CertiLean.Tactic.Header.UInt64.toInt_i16_unsigned]
      apply UInt32.toNat_inj.mp
      simp
    exact congrArg (fun word => some (Value.int word)) low
  · exact ⟨_, ⟨_, rfl, rfl⟩,
      congrArg (fun word => some (Value.int word)) (Word64.toInt_i32_unsigned_ofNat n)⟩
  · exact ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
  · exact ⟨_, rfl, rfl⟩

/-- The cast of the scalar branch of `lean_intN_of_nat` on the unboxed word `UInt64.ofNat n` to
`intN_t`, then the return cast to `uintN_t` of the value read back from `res`, at every memory,
give `resultValue kind n`, at every kind. -/
theorem intOfNat_casts (program : CheckedProgram) (runtime : Runtime.Interface)
    (memory : Memory.State) (kind : Source.ScalarKind) (n : Nat) :
    ∃ narrowed : Value,
      (clightModel program runtime).cast (.long (UInt64.ofNat n)) ScalarClight.uint64Type
          (clightKind kind).signedType memory = some narrowed ∧
        ∀ later : Memory.State, (clightModel program runtime).cast narrowed
            (clightKind kind).signedType (clightKind kind).width.type later =
          some (resultValue kind n) := by
  cases kind
  · refine ⟨_, rfl, fun _ => ?_⟩
    have low : Word32.cast .i8 .unsigned (Word64.toInt .i8 .signed (UInt64.ofNat n)) =
        (UInt8.ofNat n).toUInt32 := by
      rw [Word64.toInt, cast_i8_unsigned_signed]
      apply UInt32.toNat_inj.mp
      simp [Word64.lowWord]
    exact congrArg (fun word => some (Value.int word)) low
  · refine ⟨_, rfl, fun _ => ?_⟩
    have low : Word32.cast .i16 .unsigned (Word64.toInt .i16 .signed (UInt64.ofNat n)) =
        (UInt16.ofNat n).toUInt32 := by
      rw [Word64.toInt, cast_i16_unsigned_signed]
      apply UInt32.toNat_inj.mp
      simp [Word64.lowWord]
    exact congrArg (fun word => some (Value.int word)) low
  · exact ⟨_, rfl, fun _ =>
      congrArg (fun word => some (Value.int word)) (Word64.toInt_i32_unsigned_ofNat n)⟩
  · exact ⟨_, rfl, fun _ => rfl⟩
  · exact ⟨_, rfl, fun _ => rfl⟩

end Concrete

/-- The program facts of `lean_uintN_of_nat` in the checked program `program` at the identifiers
`ids`: the definition names are distinct, `ids.isScalar` is the adapted external
`lean_is_scalar`, `ids.unbox` the header's `lean_unbox` (`NatComparison.UnboxMember`), and neither name
is the parameter. The big branch's `ids.big` is not needed: the theorems run the scalar branch
only. The signed functions take `IntSlice`. -/
structure Slice (program : CheckedProgram) (ids : Identifiers) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  isScalarMember :
    (ids.isScalar, .function (AdaptedHeader.isScalarFundef NatComparison.objectPointer)) ∈
      program.input.definitions
  unboxMember : NatComparison.UnboxMember program ids.unbox
  isScalar_not_mem : ids.isScalar ∉ [ids.argument]
  unbox_not_mem : ids.unbox ∉ [ids.argument]

/-- The program facts of `lean_intN_of_nat` in the checked program `program` at the identifiers
`ids`: those of `lean_uintN_of_nat` (`Slice`), and the variable `res` of `lean_intN_of_nat`
(`ids.intResult`) is neither `ids.isScalar`, `ids.unbox` nor the parameter. Only the signed
functions take these three facts: `lean_uintN_of_nat` has no local variable. The big branch's
`ids.intBig` is not needed. -/
structure IntSlice (program : CheckedProgram) (ids : Identifiers) : Prop
    extends Slice program ids where
  isScalar_ne_intResult : ids.isScalar ≠ ids.intResult
  unbox_ne_intResult : ids.unbox ≠ ids.intResult
  argument_ne_intResult : ids.argument ≠ ids.intResult

/-- The identifier of the function of `kind` in `slicesProgram`: `9` to `13`. -/
def functionIdentifier : Source.ScalarKind → Clight.Ident
  | .uint8 => .bit1 (.bit0 (.bit0 .one))
  | .uint16 => .bit0 (.bit1 (.bit0 .one))
  | .uint32 => .bit1 (.bit1 (.bit0 .one))
  | .uint64 => .bit0 (.bit0 (.bit1 .one))
  | .usize => .bit1 (.bit0 (.bit1 .one))

/-- The identifier of the signed function of `kind` in `slicesProgram`: `14` to `18`. -/
def intFunctionIdentifier : Source.ScalarKind → Clight.Ident
  | .uint8 => .bit0 (.bit1 (.bit1 .one))
  | .uint16 => .bit1 (.bit1 (.bit1 .one))
  | .uint32 => .bit0 (.bit0 (.bit0 (.bit0 .one)))
  | .uint64 => .bit1 (.bit0 (.bit0 (.bit0 .one)))
  | .usize => .bit0 (.bit1 (.bit0 (.bit0 .one)))

/-- The kinds, in order. -/
def kinds : List Source.ScalarKind := [.uint8, .uint16, .uint32, .uint64, .usize]

/-- A checked program with the slice at `OfNatClight.sliceIdentifiers`: `lean_is_scalar` at `1`,
`lean_unbox` at `2`, the five functions `lean_uintN_of_nat` at `functionIdentifier` and the five
functions `lean_intN_of_nat` at `intFunctionIdentifier` (their large branches call
`lean_uintN_of_big_nat` and `lean_intN_of_big_int`, which the program does not declare), and no
composite type. -/
def slicesProgram : CheckedProgram where
  input :=
    { compositeTypes := []
      definitions :=
        (OfNatClight.sliceIdentifiers.isScalar,
            .function (AdaptedHeader.isScalarFundef NatComparison.objectPointer)) ::
          (OfNatClight.sliceIdentifiers.unbox, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context unboxEntry.spec)) ::
          (kinds.map fun kind =>
            (functionIdentifier kind, .function (.internal
              (clight1OfNatFunction (clightKind kind) NatComparison.objectPointer
                OfNatClight.sliceIdentifiers)))) ++
          kinds.map fun kind =>
            (intFunctionIdentifier kind, .function (.internal
              (clight1IntOfNatFunction (clightKind kind) NatComparison.objectPointer
                OfNatClight.sliceIdentifiers)))
      publicNames := kinds.map functionIdentifier ++ kinds.map intFunctionIdentifier
      main := functionIdentifier .uint8 }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- `slicesProgram` has the slices of both signednesses at `OfNatClight.sliceIdentifiers`: the
`IntSlice` of the signed functions, whose `toSlice` is the `Slice` of the unsigned ones. -/
theorem slice_slicesProgram : IntSlice slicesProgram OfNatClight.sliceIdentifiers where
  namesNodup := by decide
  isScalarMember := .head _
  unboxMember := .external (.tail _ (.head _))
  isScalar_not_mem := by decide
  unbox_not_mem := by decide
  isScalar_ne_intResult := by decide
  unbox_ne_intResult := by decide
  argument_ne_intResult := by decide

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ids : Identifiers}

/--
The call of the Clight1 `lean_uintN_of_nat` of `kind` in the concrete model under the slice, on
the tagged word of `n < 2 ^ 63`, at a runtime that includes the adapted `lean_is_scalar` and the
contracts at `ghost`: from `memory`, the call from every caller frame runs back to the caller,
which executes `skip` with `resultValue kind n` (`n` modulo the width of `kind`) in the
temporary, in a memory that preserves every block of `memory`. The traces do not depend on the
caller frame.
-/
theorem ofNat_callReturn (slice : Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost) (kind : Source.ScalarKind) {n : Nat}
    (small : n < 2 ^ 63) (memory : Memory.State) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling
            (.internal (clight1OfNatFunction (clightKind kind) NatComparison.objectPointer ids))
            [.long (taggedWord n)]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target (resultValue kind n)) finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (clight1OfNatFunction (clightKind kind) NatComparison.objectPointer ids) ids.argument
      NatComparison.objectPointer (.long (taggedWord n)) memory rfl rfl (.pointer _ _)
  obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  let isScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      slice.isScalarMember locals (entry.localAbsent slice.isScalar_not_mem)
  obtain ⟨_, member, type, innerMemory, kept, _, run⟩ :=
    slice.unboxMember.callReturn contracts (taggedWord n) bodyMemory
  rw [taggedWord_shiftRight small] at run
  let unbox :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      member locals (entry.localAbsent slice.unbox_not_mem)
  obtain ⟨converted, casts, returnCast⟩ := ofNat_casts program runtime innerMemory kind n
  obtain ⟨finalMemory, freeLocals, preservation⟩ :=
    Memory.functionEntry_freeLocalsAfterPreservation program runtime entry kept
  exact ⟨finalMemory, preservation, OfNatClight.clight1_ofNat_steps_of_unboxSteps entry
    (fun _ => read.evaluation) rfl rfl isScalarFunction.evaluation isScalarFunction.findFunction
    (isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd n))) rfl rfl
    (type ▸ unbox.evaluation) unbox.findFunction type run casts returnCast freeLocals⟩

/--
The call of the Clight1 `lean_intN_of_nat` of `kind` in the concrete model under the slice, on
the tagged word of `n < 2 ^ 63`, at a runtime that includes the adapted `lean_is_scalar` and the
contracts at `ghost`: from `memory`, the call from every caller frame runs back to the caller,
which executes `skip` with `resultValue kind n` (`n` modulo the width of `kind`) in the
temporary, in a memory that preserves every block of `memory`. The scalar branch stores the
`intN_t` cast of `lean_unbox(a)` in the variable `res`, a block that `memory` does not have, and
the return reads it back. The traces do not depend on the caller frame.
-/
theorem intOfNat_callReturn (slice : IntSlice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost) (kind : Source.ScalarKind) {n : Nat}
    (small : n < 2 ^ 63) (memory : Memory.State) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling
            (.internal
              (clight1IntOfNatFunction (clightKind kind) NatComparison.objectPointer ids))
            [.long (taggedWord n)]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target (resultValue kind n)) finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (clight1IntOfNatFunction (clightKind kind) NatComparison.objectPointer ids)
      [.long (taggedWord n)] memory
      (by simpa [clight1IntOfNatFunction] using slice.argument_ne_intResult)
      (fun _ member => by
        rw [List.mem_singleton.1 member]
        exact .pointer _ _)
      rfl
  obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  obtain ⟨resultBlock, resultLookup⟩ :=
    entry.variableLookup (identifier := ids.intResult) (type := (clightKind kind).signedType)
      (List.mem_singleton_self _)
  have absent {name : Clight.Ident} (notArgument : name ∉ [ids.argument])
      (notResult : name ≠ ids.intResult) : name ∉ [ids.argument, ids.intResult] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun same => notArgument (List.mem_singleton.2 same), notResult⟩
  let isScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      slice.isScalarMember locals
      (entry.localAbsent (absent slice.isScalar_not_mem slice.isScalar_ne_intResult))
  obtain ⟨_, member, type, innerMemory, kept, _, run⟩ :=
    slice.unboxMember.callReturn contracts (taggedWord n) bodyMemory
  rw [taggedWord_shiftRight small] at run
  let unbox :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      member locals
      (entry.localAbsent (absent slice.unbox_not_mem slice.unbox_ne_intResult))
  obtain ⟨narrowed, narrowCast, unsignedCast⟩ := intOfNat_casts program runtime innerMemory kind n
  have casted := (byValueAssignment program runtime).castedAfterCast narrowCast
  have byValue : ClightSemantics.ByValueType (clightKind kind).signedType := by
    cases kind <;> first | exact .int _ _ _ | exact .long _ _
  -- The nested call may allocate its own frame. The caller's result slot survives it.
  have invariant :=
    (Memory.functionEntry_localAllocationInvariant program runtime entry).ofPreservesExistingBlocks kept
  obtain ⟨storedMemory, assignment⟩ :=
    (Memory.LocalAllocationInvariant.toStoresAvailable (program := program) (runtime := runtime)
      invariant).scalar (value := narrowed) byValue resultLookup
  have resultFresh : ¬ memory.validBlock resultBlock :=
    Memory.functionEntry_blocksOfLocalsFresh program runtime entry (resultBlock, 0, _)
      (List.mem_map.mpr ⟨(ids.intResult, (resultBlock, _)),
        (locals.elementsLookup ids.intResult (resultBlock, _)).mpr resultLookup, rfl⟩)
  obtain ⟨finalMemory, freeLocals⟩ :=
    Memory.LocalAllocationInvariant.freeLocalsExists (runtime := runtime)
      (Memory.LocalAllocationInvariant.assign (runtime := runtime)
        invariant assignment)
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have preservation : memory.PreservesExistingBlocks finalMemory :=
    (((Memory.functionEntry_preservesExistingBlocks program runtime entry).trans kept).assignLocation
      resultFresh assignment).freeList
      (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) freeLocals
  have resultRead : ∀ later : ClightSemantics.TempEnvironment (clightModel program runtime),
      ClightSemantics.EvalExpr (clightModel program runtime) locals later storedMemory
        (.variable ids.intResult (clightKind kind).signedType) narrowed :=
    fun _ => .lvalue (.local resultLookup)
      ((byValueAssignment program runtime).byValueReadback byValue casted assignment)
  have eval := unbox.evaluation
  rw [type] at eval
  exact ⟨finalMemory, preservation, OfNatClight.clight1_intOfNat_inner_steps
    (inner := OfNatClight.unboxInner ids) entry
    (fun _ => read.evaluation) rfl rfl isScalarFunction.evaluation isScalarFunction.findFunction
    (isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd n))) rfl rfl
    eval unbox.findFunction type (fun t k => run _ _ _ t k)
    resultLookup narrowCast (casted innerMemory) assignment resultRead
    (unsignedCast storedMemory)
    ((byValueAssignment program runtime).castedAfterCast (unsignedCast storedMemory) storedMemory)
    freeLocals⟩

/--
A source step on the tagged `n` that keeps the state `state` and returns `result` has a
`ClightCallRunAt good` of the Clight function `function`, for every invariant `good` of the world,
the source state and the memory that the call keeps (`keeps`: `good` at a world that
`AllocationStateRelation` relates to a memory gives `good` at every world that extends it and at
every memory that preserves the blocks of that memory), if `value` represents `result` in every
world (`related`) and, from every memory, the call of `function` on the tagged word of `n` runs
back to the caller with `value` in its temporary, in a memory that preserves every block, with
traces that do not depend on the caller frame (`callReturn`). Such an invariant is the
memory-reading invariant `MpzTied ghost entry` of a ghost with the frame law (`MpzGhost.Framed`):
the call changes no existing block, and a source address maps to a valid block
(`AllocationStateRelation.heapBlockValid`).
-/
theorem callRunAt_of_tagged
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {n : Nat} {value : Value}
    {result : CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (related : ∀ allocation : BlockAllocation, allocation.ValueRelation result value)
    (callReturn : ∀ memory : Memory.State,
      ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
        ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
          (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
          (continuation : ClightSemantics.Continuation (clightModel program runtime)),
          ClightSemantics.Steps (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            (.calling (.internal function) [.long (taggedWord n)]
              (.call (some target) caller callerLocals callerTemps continuation) memory)
            traces
            (.executing caller .skip continuation callerLocals
              (callerTemps.set target value) finalMemory))
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped [.tagged n] state
      state result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid relatedArguments _
  obtain ⟨x, rfl, relatedX⟩ :
      ∃ x, argumentValues = [x] ∧ allocation.ValueRelation (.tagged n) x := by
    cases relatedArguments with
    | cons relatedX rest =>
        cases rest
        exact ⟨_, rfl, relatedX⟩
  obtain ⟨representation, -⟩ := relatedX
  cases representation
  obtain ⟨finalMemory, preservation, traces, run⟩ := callReturn memory
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ := relation.preserveTarget preservation
  exact ⟨_, finalMemory, laterAllocation, traces,
    run caller temporary callerLocals callerTemps continuation, extension,
    preservation.preservesReservedBlocks valid, laterRelation,
    keeps relation holds extension preservation, related laterAllocation, typed⟩

/--
A source step of an `ofNat` extern `name` of the kind `kind` of either signedness
(`ScalarKind.ofNatName`) from `state` to `finalState` with the result `result` has a
`ClightCallRunAt good` of the Clight function `function`, for every invariant `good` that the call
keeps (`keeps`, as in `callRunAt_of_tagged`), if, from every memory, the call of `function` on the
tagged word of every `n < 2 ^ 63` runs back to the caller with `resultValue kind n` in its
temporary, in a memory that preserves every block, with traces that do not depend on the caller
frame (`callReturn`; `ofNat_callReturn`, `intOfNat_callReturn`).
-/
theorem callRunAt_of_callReturn
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {kind : Source.ScalarKind} {signed : Bool}
    {name : Lean.Name} {arguments : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (callReturn : ∀ {n : Nat}, n < 2 ^ 63 → ∀ memory : Memory.State,
      ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
        ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
          (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
          (continuation : ClightSemantics.Continuation (clightModel program runtime)),
          ClightSemantics.Steps (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            (.calling (.internal function) [.long (taggedWord n)]
              (.call (some target) caller callerLocals callerTemps continuation) memory)
            traces
            (.executing caller .skip continuation callerLocals
              (callerTemps.set target (resultValue kind n)) finalMemory))
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (named : kind.ofNatName signed = name)
    (step : Source.Model.Prim name arguments state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped arguments state
      finalState result := by
  obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.uintOfNat_inv named step
  exact callRunAt_of_tagged (resultValue_related · kind n)
    (callReturn (by rw [← CertiLean.Runtime.smallNatBound_lean64]; exact small)) keeps typed

end Concrete

section Refinement

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ids : Identifiers}

/--
**`lean_uintN_of_nat` and `lean_intN_of_nat` refine the source `ofNat` externs under every
invariant the call keeps.** Under the slice, at a runtime that includes the adapted
`lean_is_scalar` and the contracts at a ghost `ghost` (every ghost: the call reads no MPZ object),
a source step of the `ofNat` extern `name` of the kind `kind` and the signedness `signed`
(`ScalarKind.ofNatName`: `UInt8.ofNat`, …, `USize.ofNat` at `signed = false`, `Int8.ofNat`, …,
`ISize.ofNat` at `signed = true`) from `state` to `finalState` with the result `result` has a
`ClightCallRunAt good` of the Clight1 function of `kind` and `signed` (`lean_uintN_of_nat` or
`lean_intN_of_nat`), for every invariant `good` of the world, the source state and the memory that
a call keeping the state and every existing block keeps (`keeps`), such as `MpzTied ghost entry` at
a ghost with the frame law (`MpzTied.of_preservesExistingBlocks`). The source step takes a tagged
`n < 2 ^ 63` (`Source.Model.Prim.uintOfNat`),
so the big branch is never run. The slice premise depends on the signedness: at `signed = false` it
is `Slice program ids` (`cond false`), the facts of `lean_uintN_of_nat`, at `signed = true` it is
`IntSlice program ids`, which also keeps the variable `res` of `lean_intN_of_nat` apart from the
other identifiers.
-/
theorem clightCallRunAt {signed : Bool}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slice : cond signed (IntSlice program ids) (Slice program ids))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {kind : Source.ScalarKind}
    {name : Lean.Name} {arguments : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (named : kind.ofNatName signed = name)
    (step : Source.Model.Prim name arguments state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds
      (cond signed (clight1IntOfNatFunction (clightKind kind) NatComparison.objectPointer ids)
        (clight1OfNatFunction (clightKind kind) NatComparison.objectPointer ids))
      resultTyped arguments state finalState result := by
  cases signed
  · exact callRunAt_of_callReturn (ofNat_callReturn slice isScalar contracts kind) keeps named
      step typed
  · exact callRunAt_of_callReturn (intOfNat_callReturn slice isScalar contracts kind) keeps named
      step typed

/-- The kind whose `ofNat` extern is the canonical name of `name` (`Source.canonical`: the extern
with the C function of `name`), if any. -/
def ofSource? (name : Lean.Name) : Option Source.ScalarKind :=
  kinds.find? fun kind => kind.ofNatName = Source.canonical name

/-- `ofSource?` finds the kind of the canonical name. -/
theorem ofNatName_of_ofSource? {name : Lean.Name} {kind : Source.ScalarKind}
    (found : ofSource? name = some kind) : kind.ofNatName = Source.canonical name := by
  unfold ofSource? at found
  simpa using List.find?_some found

/-- The kind whose signed `ofNat` extern (`Int8.ofNat`, …, `ISize.ofNat`) is the canonical name of
`name`, if any. -/
def intOfSource? (name : Lean.Name) : Option Source.ScalarKind :=
  kinds.find? fun kind => kind.ofNatName true = Source.canonical name

/-- `intOfSource?` finds the kind of the canonical name. -/
theorem ofNatName_true_of_intOfSource? {name : Lean.Name} {kind : Source.ScalarKind}
    (found : intOfSource? name = some kind) : kind.ofNatName true = Source.canonical name := by
  unfold intOfSource? at found
  simpa using List.find?_some found

/-- The Clight functions of the kinds `selected` at the signedness `signed`: at `signed = false`
every name whose canonical name is the `ofNat` extern of a kind `kind` with `selected kind` maps
to the Clight1 `lean_uintN_of_nat` of `kind` over the identifiers `ids kind`, at `signed = true`
every name whose canonical name is the signed `ofNat` extern of such a kind to its Clight1
`lean_intN_of_nat` over the same identifiers, and no other name maps to a function. -/
def functions (selected : Source.ScalarKind → Bool) (ids : Source.ScalarKind → Identifiers)
    (signed : Bool := false) : Lean.Name → Option Clight.Function :=
  fun name =>
    ((cond signed intOfSource? ofSource? name).filter selected).map fun kind =>
      cond signed (clight1IntOfNatFunction (clightKind kind) NatComparison.objectPointer (ids kind))
        (clight1OfNatFunction (clightKind kind) NatComparison.objectPointer (ids kind))

/--
**The `ofNat` externs refine on the call route under every invariant their calls keep.** For a
signedness `signed`, identifiers `ids kind` of every kind of `selected` under its slice of
`program`, at a runtime that includes the adapted `lean_is_scalar` and the contracts at a ghost
`ghost` (every ghost), every module `P` that declares no name whose canonical name is an `ofNat`
extern of signedness `signed` (`undeclared`), and every invariant `good` that a call keeping the
state and every existing block keeps (`keeps`), the typed calls of the modeled externs
(`Source.Model.prim`) refine over `functions selected ids signed` under `good`
(`CallsRefineAt good`): a call of `UInt8.ofNat`, …,
`USize.ofNat` (`signed = false`) or of `Int8.ofNat`, …, `ISize.ofNat` (`signed = true`), or of
another constant with its C function (`Source.Model.Prim.toCanonical`), keeps the state, and
`clightCallRunAt` runs it on Clight. At `signed = false` the premises are those of the unsigned
functions only: `slices` gives `Slice` (`cond false`) and `undeclared` ranges over the unsigned
names; at `signed = true` `slices` gives `IntSlice` and `undeclared` ranges over the signed names.
Instance: `good := MpzTied ghost entry` at a ghost with the frame law
(`MpzTied.of_preservesExistingBlocks`), the call premise of
`CalleeBodyReady.framedLocatedRecursive_mpzTied`.
-/
theorem callsRefineAt_prim {signed : Bool} {selected : Source.ScalarKind → Bool}
    {ids : Source.ScalarKind → Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slices : ∀ kind : Source.ScalarKind, selected kind = true →
      cond signed (IntSlice program (ids kind)) (Slice program (ids kind)))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, ∀ kind : Source.ScalarKind,
      Source.canonical d.name ≠ kind.ofNatName signed) :
    CallsRefineAt good program runtime projectionIds P (functions selected ids signed)
      Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  obtain ⟨kind, found, rfl⟩ := Option.map_eq_some_iff.1 mapped
  obtain ⟨found, chosen⟩ := Option.filter_eq_some_iff.1 found
  have named : kind.ofNatName signed = Source.canonical name := by
    cases signed
    · exact ofNatName_of_ofSource? found
    · exact ofNatName_true_of_intOfSource? found
  have step : Source.Model.Prim (kind.ofNatName signed) arguments state finalState result := by
    rw [named]
    exact Source.Model.Prim.toCanonical call
  obtain ⟨_, _, rfl, rfl, _⟩ := Source.Model.Prim.uintOfNat_inv rfl step
  refine ⟨fun _ => rfl,
    clightCallRunAt (signed := signed) (slices kind chosen) isScalar contracts
      (fun _ _ _ _ _ relation => keeps relation) rfl step ?_⟩
  rintro ⟨d, member, declared⟩
  exact (undeclared d member kind (by rw [declared]; exact named.symm)).elim

end Refinement

/-! ## `lean_intN_of_int` -/

/-- `lean_scalar_to_int64` (lean.h:1961) on the tagged payload of a small `i`
(`Source.Model.IntSmall`): the sign extension to 64 bits of `(int)(unsigned)` of `lean_unbox` is
the word of `i` modulo `2 ^ 64`. -/
theorem scalarToInt64_taggedWord {i : Int} (small : Source.Model.IntSmall i) :
    Word32.toLong .signed (Word64.lowWord (taggedWord (Source.Model.intPayload i) >>> 1)) =
      UInt64.ofNat (i % 2 ^ 64).toNat := by
  have payload := Source.Model.intPayload_lt i
  rw [taggedWord_shiftRight (by omega)]
  unfold Source.Model.IntSmall Source.Model.intPayload at *
  apply UInt64.toBitVec_inj.mp
  simp only [Word32.toLong, Word64.lowWord, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat',
    UInt32.toBitVec_ofBitVec, BitVec.truncate_eq_setWidth]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  simp only [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [Int.bmod]
  split <;> split <;> omega

/-- The variable `res` of `lean_intN_of_int` is stored at its own type `intN_t`: the cast to
`intN_t` (`OfNatClight.ofIntInner`) or, for `int64_t`, the result type `int64_t` of
`lean_scalar_to_int64`. -/
theorem ofIntInner_storeType (kind : OfNatClight.Kind) (scalarToInt64 : Clight.Ident) :
    cond (OfNatClight.ofIntInner kind scalarToInt64).cast kind.signedType
        (OfNatClight.ofIntInner kind scalarToInt64).result = kind.signedType := by
  cases kind <;> rfl

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/-- The cast of the scalar branch of `lean_intN_of_int` (`OfNatClight.InnerCast` at
`OfNatClight.ofIntInner`) on the word `UInt64.ofNat m` that `lean_scalar_to_int64` returns, the
store cast of `res` and the return cast to `uintN_t` of the value read back, at every memory,
give `resultValue kind m`, at every kind. The cast from `int64_t` agrees with the cast from
`uint64_t` of `lean_intN_of_nat` (`intOfNat_casts`); `lean_int64_of_int` has no cast. -/
theorem ofInt_casts (program : CheckedProgram) (runtime : Runtime.Interface)
    (memory : Memory.State) (kind : Source.ScalarKind) (m : Nat) (scalarToInt64 : Clight.Ident) :
    ∃ narrowed : Value,
      OfNatClight.InnerCast (clightModel program runtime) (clightKind kind)
          (OfNatClight.ofIntInner (clightKind kind) scalarToInt64) memory
          (.long (UInt64.ofNat m)) narrowed ∧
        (∀ later : Memory.State, (clightModel program runtime).cast narrowed
            (clightKind kind).signedType (clightKind kind).signedType later = some narrowed) ∧
        ∀ later : Memory.State, (clightModel program runtime).cast narrowed
            (clightKind kind).signedType (clightKind kind).width.type later =
          some (resultValue kind m) := by
  obtain ⟨narrowed, narrowCast, unsignedCast⟩ := intOfNat_casts program runtime memory kind m
  refine ⟨narrowed, ?_, (byValueAssignment program runtime).castedAfterCast narrowCast,
    unsignedCast⟩
  cases kind
  · exact narrowCast
  · exact narrowCast
  · exact narrowCast
  · exact (Option.some.inj narrowCast).symm
  · exact narrowCast

end Concrete

/-- The program facts of `lean_intN_of_int` in the checked program `program` at the identifiers
`ids` and the identifier `scalarToInt64` of `lean_scalar_to_int64`: those of `lean_uintN_of_nat`
(`Slice`; `ids.unbox` is the `lean_unbox` that `lean_scalar_to_int64` calls),
`scalarToInt64` is the Clight1 `lean_scalar_to_int64` over `ids.unbox`, `ids.argument` and
`ids.resultTemporary` (`clight1ScalarToIntFunction` at `int64_t`) and not the parameter, and the
variable `res` (`ids.intResult`) is neither `ids.isScalar`, `scalarToInt64` nor the parameter.
The big branch's `ids.intBig` is not needed. -/
structure OfIntSlice (program : CheckedProgram) (ids : Identifiers)
    (scalarToInt64 : Clight.Ident) : Prop extends Slice program ids where
  scalarToInt64Member :
    (scalarToInt64, .function (.internal (NatCompareClight.clight1ScalarToIntFunction
      NatComparison.objectPointer ids.unbox ids.argument ids.resultTemporary
      (.long .signed Clight.noAttr)))) ∈ program.input.definitions
  scalarToInt64_not_mem : scalarToInt64 ∉ [ids.argument]
  isScalar_ne_intResult : ids.isScalar ≠ ids.intResult
  scalarToInt64_ne_intResult : scalarToInt64 ≠ ids.intResult
  argument_ne_intResult : ids.argument ≠ ids.intResult

/-- The identifier of `lean_scalar_to_int64` in `ofIntSlicesProgram`: `3`. -/
def scalarToInt64Identifier : Clight.Ident := .bit1 .one

/-- A checked program with the slice of `lean_intN_of_int` at `OfNatClight.sliceIdentifiers` and
`scalarToInt64Identifier`: `lean_is_scalar` at `1`, `lean_unbox` at `2`, `lean_scalar_to_int64`
at `3` and the five functions `lean_intN_of_int` at `intFunctionIdentifier` (their large
branches call `lean_intN_of_big_int`, which the program does not declare), and no composite
type. -/
def ofIntSlicesProgram : CheckedProgram where
  input :=
    { compositeTypes := []
      definitions :=
        (OfNatClight.sliceIdentifiers.isScalar,
            .function (AdaptedHeader.isScalarFundef NatComparison.objectPointer)) ::
          (OfNatClight.sliceIdentifiers.unbox, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context unboxEntry.spec)) ::
          (scalarToInt64Identifier, .function (.internal
            (NatCompareClight.clight1ScalarToIntFunction NatComparison.objectPointer
              OfNatClight.sliceIdentifiers.unbox OfNatClight.sliceIdentifiers.argument
              OfNatClight.sliceIdentifiers.resultTemporary (.long .signed Clight.noAttr)))) ::
          kinds.map fun kind =>
            (intFunctionIdentifier kind, .function (.internal
              (clight1IntOfNatFunction (clightKind kind) NatComparison.objectPointer
                OfNatClight.sliceIdentifiers
                (OfNatClight.ofIntInner (clightKind kind) scalarToInt64Identifier))))
      publicNames := kinds.map intFunctionIdentifier
      main := intFunctionIdentifier .uint8 }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- `ofIntSlicesProgram` has the slice of `lean_intN_of_int` at `OfNatClight.sliceIdentifiers`
and `scalarToInt64Identifier`. -/
theorem ofIntSlice_ofIntSlicesProgram :
    OfIntSlice ofIntSlicesProgram OfNatClight.sliceIdentifiers scalarToInt64Identifier where
  namesNodup := by decide
  isScalarMember := .head _
  unboxMember := .external (.tail _ (.head _))
  isScalar_not_mem := by decide
  unbox_not_mem := by decide
  scalarToInt64Member := .tail _ (.tail _ (.head _))
  scalarToInt64_not_mem := by decide
  isScalar_ne_intResult := by decide
  scalarToInt64_ne_intResult := by decide
  argument_ne_intResult := by decide

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ids : Identifiers}

/--
The call of the Clight1 `lean_intN_of_int` of `kind` (`clight1IntOfNatFunction` at the inner call
`OfNatClight.ofIntInner` of `lean_scalar_to_int64`) in the concrete model under the slice, on
the tagged payload of a small `i` (`Source.Model.IntSmall`, `Source.Model.intPayload`), at a
runtime that includes the adapted `lean_is_scalar` and the contracts at `ghost`: from `memory`,
the call from every caller frame runs back to the caller, which executes `skip` with
`resultValue kind (i % 2 ^ 64).toNat` (`i` modulo the width of `kind`) in the temporary, in a
memory that preserves every block of `memory`. The scalar branch calls `lean_scalar_to_int64`
(`NatComparison.scalarToInt64_callReturn`), stores the `intN_t` cast of its result in the variable
`res`, a block that `memory` does not have, and the return reads it back. The traces do not
depend on the caller frame.
-/
theorem ofInt_callReturn {scalarToInt64 : Clight.Ident}
    (slice : OfIntSlice program ids scalarToInt64)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost) (kind : Source.ScalarKind) {i : Int}
    (small : Source.Model.IntSmall i) (memory : Memory.State) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling
            (.internal
              (clight1IntOfNatFunction (clightKind kind) NatComparison.objectPointer ids
                (OfNatClight.ofIntInner (clightKind kind) scalarToInt64)))
            [.long (taggedWord (Source.Model.intPayload i))]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target (resultValue kind (i % 2 ^ 64).toNat)) finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (clight1IntOfNatFunction (clightKind kind) NatComparison.objectPointer ids
        (OfNatClight.ofIntInner (clightKind kind) scalarToInt64))
      [.long (taggedWord (Source.Model.intPayload i))] memory
      (by simpa [clight1IntOfNatFunction] using slice.argument_ne_intResult)
      (fun _ member => by
        rw [List.mem_singleton.1 member]
        exact .pointer _ _)
      rfl
  obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  obtain ⟨resultBlock, resultLookup⟩ :=
    entry.variableLookup (identifier := ids.intResult) (type := (clightKind kind).signedType)
      (List.mem_singleton_self _)
  have absent {name : Clight.Ident} (notArgument : name ∉ [ids.argument])
      (notResult : name ≠ ids.intResult) : name ∉ [ids.argument, ids.intResult] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun same => notArgument (List.mem_singleton.2 same), notResult⟩
  let isScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      slice.isScalarMember locals
      (entry.localAbsent (absent slice.isScalar_not_mem slice.isScalar_ne_intResult))
  let innerFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      slice.scalarToInt64Member locals
      (entry.localAbsent (absent slice.scalarToInt64_not_mem slice.scalarToInt64_ne_intResult))
  obtain ⟨innerMemory, innerPreservation, innerTraces, innerRun⟩ :=
    NatComparison.scalarToInt_callReturn_at (returnType := .long .signed Clight.noAttr)
      (returned := .long (Word32.toLong .signed (Word64.lowWord
        (taggedWord (Source.Model.intPayload i) >>> 1))))
      slice.namesNodup slice.unboxMember slice.unbox_not_mem contracts (taggedWord (Source.Model.intPayload i)) (fun _ => rfl) bodyMemory
  rw [scalarToInt64_taggedWord small] at innerRun
  obtain ⟨narrowed, narrowCast, casted, unsignedCast⟩ :=
    ofInt_casts program runtime innerMemory kind (i % 2 ^ 64).toNat scalarToInt64
  have byValue : ClightSemantics.ByValueType (clightKind kind).signedType := by
    cases kind <;> first | exact .int _ _ _ | exact .long _ _
  have invariant :=
    (Memory.functionEntry_localAllocationInvariant program runtime entry).ofPreservesExistingBlocks
      innerPreservation
  obtain ⟨storedMemory, assignment⟩ :=
    (Memory.LocalAllocationInvariant.toStoresAvailable (program := program) (runtime := runtime)
      invariant).scalar (value := narrowed) byValue resultLookup
  have resultFresh : ¬ memory.validBlock resultBlock :=
    Memory.functionEntry_blocksOfLocalsFresh program runtime entry (resultBlock, 0, _)
      (List.mem_map.mpr ⟨(ids.intResult, (resultBlock, _)),
        (locals.elementsLookup ids.intResult (resultBlock, _)).mpr resultLookup, rfl⟩)
  obtain ⟨finalMemory, freeLocals⟩ :=
    Memory.LocalAllocationInvariant.freeLocalsExists (runtime := runtime)
      (Memory.LocalAllocationInvariant.assign (runtime := runtime) invariant assignment)
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have preservation : memory.PreservesExistingBlocks finalMemory :=
    (((Memory.functionEntry_preservesExistingBlocks program runtime entry).trans
      innerPreservation).assignLocation resultFresh assignment).freeList
      (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) freeLocals
  have resultRead : ∀ later : ClightSemantics.TempEnvironment (clightModel program runtime),
      ClightSemantics.EvalExpr (clightModel program runtime) locals later storedMemory
        (.variable ids.intResult (clightKind kind).signedType) narrowed :=
    fun _ => .lvalue (.local resultLookup)
      ((byValueAssignment program runtime).byValueReadback byValue casted assignment)
  have storeCast : (clightModel program runtime).cast narrowed
      (cond (OfNatClight.ofIntInner (clightKind kind) scalarToInt64).cast
        (clightKind kind).signedType
        (OfNatClight.ofIntInner (clightKind kind) scalarToInt64).result)
      (clightKind kind).signedType innerMemory = some narrowed := by
    rw [ofIntInner_storeType]
    exact casted innerMemory
  exact ⟨finalMemory, preservation, OfNatClight.clight1_intOfNat_inner_steps entry
    (fun _ => read.evaluation) rfl rfl isScalarFunction.evaluation isScalarFunction.findFunction
    (isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd _))) rfl rfl
    innerFunction.evaluation innerFunction.findFunction rfl
    (fun temps continuation => innerRun _ _ _ temps continuation) resultLookup narrowCast
    storeCast assignment resultRead (unsignedCast storedMemory)
    ((byValueAssignment program runtime).castedAfterCast (unsignedCast storedMemory) storedMemory)
    freeLocals⟩

end Concrete

section Refinement

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ids : Identifiers}

/--
**`lean_intN_of_int` refines the source `ofInt` externs under every invariant their calls keep.**
Under the slice of `lean_intN_of_int` (`OfIntSlice`), at a runtime that includes the adapted
`lean_is_scalar` and the contracts at a ghost `ghost` (every ghost: the call reads no MPZ object),
a source step of the `ofInt` extern `name` of the kind `kind` (`ScalarKind.ofIntName`:
`Int8.ofInt`, …, `ISize.ofInt`) from `state` to `finalState` with the result `result` has a
`ClightCallRunAt good` of the Clight1 `lean_intN_of_int` of `kind`, for every invariant `good` of
the world, the source state and the memory that a call keeping the state and every existing block
keeps (`keeps`), such as `MpzTied ghost entry` at a ghost with the frame law
(`MpzTied.of_preservesExistingBlocks`). The source step takes the tagged payload of a small `Int`
(`Source.Model.Prim.intOfInt`), so the big branch, which calls `lean_intN_of_big_int`, is never
run.
-/
theorem ofIntCallRunAt {scalarToInt64 : Clight.Ident}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slice : OfIntSlice program ids scalarToInt64)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {kind : Source.ScalarKind}
    {name : Lean.Name} {arguments : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (named : kind.ofIntName = name)
    (step : Source.Model.Prim name arguments state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds
      (clight1IntOfNatFunction (clightKind kind) NatComparison.objectPointer ids
        (OfNatClight.ofIntInner (clightKind kind) scalarToInt64))
      resultTyped arguments state finalState result := by
  obtain ⟨i, small, rfl, rfl, rfl⟩ := Source.Model.Prim.intOfInt_inv named step
  have related (allocation : BlockAllocation) :
      allocation.ValueRelation (.scalar (kind.scalar (kind.ofIntWord i)))
        (resultValue kind (i % 2 ^ 64).toNat) :=
    resultValue_related allocation kind _
  exact callRunAt_of_tagged related (ofInt_callReturn slice isScalar contracts kind small) keeps
    typed

/-- The kind whose `ofInt` extern (`Int8.ofInt`, …, `ISize.ofInt`) is the canonical name of
`name`, if any. -/
def ofIntSource? (name : Lean.Name) : Option Source.ScalarKind :=
  kinds.find? fun kind => kind.ofIntName = Source.canonical name

/-- `ofIntSource?` finds the kind of the canonical name. -/
theorem ofIntName_of_ofIntSource? {name : Lean.Name} {kind : Source.ScalarKind}
    (found : ofIntSource? name = some kind) : kind.ofIntName = Source.canonical name := by
  unfold ofIntSource? at found
  simpa using List.find?_some found

/-- The Clight functions of the `ofInt` externs of the kinds `selected`: every name whose
canonical name is the `ofInt` extern of a kind `kind` with `selected kind` maps to the Clight1
`lean_intN_of_int` of `kind` over the identifiers `ids kind` and the identifier `scalarToInt64` of
`lean_scalar_to_int64`, and no other name maps to a function. -/
def ofIntFunctions (selected : Source.ScalarKind → Bool) (ids : Source.ScalarKind → Identifiers)
    (scalarToInt64 : Clight.Ident) : Lean.Name → Option Clight.Function :=
  fun name =>
    ((ofIntSource? name).filter selected).map fun kind =>
      clight1IntOfNatFunction (clightKind kind) NatComparison.objectPointer (ids kind)
        (OfNatClight.ofIntInner (clightKind kind) scalarToInt64)

/--
**The `ofInt` externs refine on the call route under every invariant their calls keep.** For
identifiers `ids kind` of every kind of `selected` under the slice of `lean_intN_of_int` of
`program` at the identifier `scalarToInt64` of `lean_scalar_to_int64` (`OfIntSlice`), at a runtime
that includes the adapted `lean_is_scalar` and the contracts at a ghost `ghost` (every ghost),
every module `P` that declares no name whose canonical name is an `ofInt` extern (`undeclared`),
and every invariant `good` that a call keeping the state and every existing block keeps
(`keeps`), the typed calls of the modeled externs (`Source.Model.prim`) refine over
`ofIntFunctions selected ids scalarToInt64` under `good` (`CallsRefineAt good`): a call of
`Int8.ofInt`, …, `ISize.ofInt`, or of another constant with its C function
(`Source.Model.Prim.toCanonical`), keeps the state, and `ofIntCallRunAt` runs it on Clight.
Instance: `good := MpzTied ghost entry` at a ghost with the frame law
(`MpzTied.of_preservesExistingBlocks`), the call premise of
`CalleeBodyReady.framedLocatedRecursive_mpzTied`.
-/
theorem callsRefineAt_ofInt {selected : Source.ScalarKind → Bool}
    {ids : Source.ScalarKind → Identifiers} {scalarToInt64 : Clight.Ident}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slices : ∀ kind : Source.ScalarKind, selected kind = true →
      OfIntSlice program (ids kind) scalarToInt64)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, ∀ kind : Source.ScalarKind,
      Source.canonical d.name ≠ kind.ofIntName) :
    CallsRefineAt good program runtime projectionIds P
      (ofIntFunctions selected ids scalarToInt64) Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  obtain ⟨kind, found, rfl⟩ := Option.map_eq_some_iff.1 mapped
  obtain ⟨found, chosen⟩ := Option.filter_eq_some_iff.1 found
  have named := ofIntName_of_ofIntSource? found
  have step : Source.Model.Prim kind.ofIntName arguments state finalState result := by
    rw [named]
    exact Source.Model.Prim.toCanonical call
  obtain ⟨_, _, rfl, rfl, _⟩ := Source.Model.Prim.intOfInt_inv rfl step
  refine ⟨fun _ => rfl, ofIntCallRunAt (slices kind chosen) isScalar contracts
    (fun _ _ _ _ _ relation => keeps relation) rfl step ?_⟩
  rintro ⟨d, member, declared⟩
  exact (undeclared d member kind (by rw [declared]; exact named.symm)).elim

end Refinement

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat
