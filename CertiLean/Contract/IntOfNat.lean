/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.MallocGhost
public import CertiLean.Contract.Of.Nat
public import CertiLean.Runtime.Header.NatToInt
public import CertiLean.Simulation.Contract.BigSizeToInt

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# `lean_nat_to_int` on the concrete model under the contracts

The Clight1 `lean_nat_to_int` of `Runtime/Header/NatToInt.lean` (lean.h:1977-1987), the C body of
`Int.ofNat`, in the concrete model `clightModel program runtime`, where `runtime` includes the
adapted `lean_is_scalar` (`IsScalarRuntimeLayer.Includes`) and the contracts of the layer at a
ghost `ghost` (`ContractLayer.IncludesOf Contract.layerRegistry`): `lean_unbox` and
`lean_big_size_t_to_int` (`Contract.bigSizeToIntEntry`). Every branch of the body is run:

* `heap_callReturn`: a pointer (the MPZ object of a `Nat` of `2 ^ 63` or more) is returned.
* `tagged_callReturn`: the tagged word of `n < 2 ^ 31` is returned; on the tagged word of
  `2 ^ 31 ≤ n < 2 ^ 63`, `lean_big_size_t_to_int` returns a fresh block, which the ghost reads as
  `n` when the function returns.

`AllocationStateRelation.allocateFresh` relates the source state after one allocation to a memory
with one fresh block, and `Source.Model.Prim.intOfNat_inv` inverts the source step.

`clightCallRunAt` is the source step `Source.Model.Prim.intOfNat` as a `ClightCallRunAt good` for
every invariant `good` of the world, the source state and the memory that the call keeps (`keeps`,
the steps that keep the state), that admits the call of `lean_big_size_t_to_int` (`admits`) and
that the fresh MPZ object keeps (`grows`). `clightCallRunAt_mpzTied` is its instance at the
memory-reading invariant `MpzTied` of the ghost `MpzGhost.withWord`, on every branch: the premises
are satisfiable.
`callsRefineAt_prim_of` lifts the runs at every invariant to the typed calls of the modeled
externs over `functions ids` (`CallsRefineAt`), and `callsRefineAt_prim` is it at `MpzTied` (the
call premise of `CalleeBodyReady.framedLocatedRecursive_mpzTied`), for every program with the
slice. The big branch also gives the count 1 in the writable `m_rc` field of the fresh object,
which the counted invariants of the heap need.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- Extend a world by an arbitrary fresh object. A constructor must be
represented in the fresh target block at the extended embedding. An
object with any other payload has no constructor fields to check. -/
theorem allocateFreshOfBlock {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory finalMemory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (preservation : memory.PreservesExistingBlocks finalMemory) {block : Block}
    (above : memory.nextBlock.toNat ≤ block.toNat)
    (below : block.toNat < finalMemory.nextBlock.toNat)
    (notReserved : ¬ reserved block) (object : CertiLean.Runtime.HeapObject)
    (valid : object.Valid RuntimeLimits.lean64)
    (held : ∀ (later : BlockAllocation), allocation.Extends later →
      later.sourceNext = allocation.sourceNext + 1 →
      later.embedding allocation.sourceNext = block →
      ∀ fields words bytes, object.payload = .constructor fields words bytes →
        EmbeddedConstructorBlockRelation ids later.embedding object.header fields words bytes
          finalMemory block) :
    ∃ later : BlockAllocation, allocation.Extends later ∧
      later.sourceNext = allocation.sourceNext + 1 ∧
      later.embedding allocation.sourceNext = block ∧
      AllocationStateRelation ids reserved later (source.allocate object).1 finalMemory ∧
      later.ValueRelation (source.allocate object).2 (.pointer block Offset.zero) := by
  have firstBound : allocation.targetNext.toNat ≤ block.toNat := by
    rw [← relation.targetNext_eq]
    exact above
  let middle := allocation.weakenTarget block firstBound
  have secondBound : middle.extend.targetNext.toNat ≤ finalMemory.nextBlock.toNat := by
    change (FrontendHelpers.positiveSucc block).toNat ≤ _
    rw [FrontendHelpers.positiveSucc_toNat]
    exact below
  let later := middle.extend.weakenTarget finalMemory.nextBlock secondBound
  have extension : allocation.Extends later :=
    (allocation.weakenTarget_extends block firstBound).trans
      (middle.extend_extends.trans (middle.extend.weakenTarget_extends _ secondBound))
  have mapped : later.embedding allocation.sourceNext = block := middle.extend_new
  have constructorsTransported :=
    relation.constructors.transport
      (fun _ _ lookup => relation.heapAddressBelow lookup) extension preservation
  refine ⟨later, extension, rfl, mapped, ?_, ?_⟩
  · exact {
      sourceNext_eq := by
        change source.next + 1 = allocation.sourceNext + 1
        exact congrArg (· + 1) relation.sourceNext_eq
      targetNext_eq := rfl
      sourceWellFormed := source.allocate_wellFormed object relation.sourceWellFormed valid
      avoidsReserved :=
        middle.extend.embedding.weakenTarget_avoids secondBound
          (middle.embedding.extend_avoids
            (allocation.embedding.weakenTarget_avoids firstBound relation.avoidsReserved)
            notReserved)
      constructors := by
        intro address candidate objectFields usizeFields scalarBytes lookup payload
        by_cases fresh : address = source.next
        · subst address
          have object_eq : candidate = object :=
            Option.some.inj
              (lookup.symm.trans (CertiLean.Runtime.State.allocate_lookup source object))
          subst candidate
          rw [relation.sourceNext_eq, mapped]
          exact held later extension rfl mapped _ _ _ payload
        · rw [CertiLean.Runtime.State.allocate_preserves_lookup source object address fresh]
            at lookup
          exact constructorsTransported address candidate objectFields usizeFields scalarBytes
            lookup payload }
  · change EmbeddedValueRelation later.embedding (.heap source.next) (.pointer block Offset.zero)
    rw [EmbeddedValueRelation.heap_iff, relation.sourceNext_eq, mapped]
    exact ⟨Nat.lt_succ_self _, rfl⟩

/--
One valid source object that is not a constructor, allocated at the source frontier, and one
fresh target block `block` of a later memory: from a state relation at `memory` and a later
memory `finalMemory` that preserves the blocks of `memory` and has `block` at or beyond the
frontier of `memory` and below its own, with `block` not reserved, some later world with one more
source address, which maps to `block`, relates the allocated state to `finalMemory` and the
returned address to the pointer to `block`.
-/
theorem allocateFresh {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory finalMemory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (preservation : memory.PreservesExistingBlocks finalMemory) {block : Block}
    (above : memory.nextBlock.toNat ≤ block.toNat)
    (below : block.toNat < finalMemory.nextBlock.toNat)
    (notReserved : ¬ reserved block) (object : CertiLean.Runtime.HeapObject)
    (valid : object.Valid RuntimeLimits.lean64)
    (nonConstructor : ∀ objectFields usizeFields scalarBytes,
      object.payload ≠ .constructor objectFields usizeFields scalarBytes) :
    ∃ later : BlockAllocation, allocation.Extends later ∧
      later.sourceNext = allocation.sourceNext + 1 ∧
      later.embedding allocation.sourceNext = block ∧
      AllocationStateRelation ids reserved later (source.allocate object).1 finalMemory ∧
      later.ValueRelation (source.allocate object).2 (.pointer block Offset.zero) :=
  relation.allocateFreshOfBlock preservation above below notReserved object valid
    (fun _ _ _ _ fs ws bs shape => absurd shape (nonConstructor fs ws bs))

end CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.NatToIntClight (clight1NatToIntFunction Identifiers bigType bigFundef)

/-- The unsigned comparison `v <= 2147483647` of `lean_nat_to_int` on the word of `n < 2 ^ 64`
is `n < 2 ^ 31`. -/
theorem unsignedLessEqual_ofNat {n : Nat} (fits : n < 2 ^ 64) :
    FixedWord.unsignedLessEqual (UInt64.ofNat n) (UInt64.ofNat 2147483647) = decide (n < 2 ^ 31) := by
  simp only [FixedWord.unsignedLessEqual, FixedWord.toBits, FixedWidth.unsignedLessEqual,
      BitVec.ule]
  rw [decide_eq_decide]
  simp only [UInt64.toNat_toBitVec, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
  omega

/-- The program facts of `lean_nat_to_int` in the checked program `program` at the identifiers
`ids`: distinct definition names, `ids.isScalar` the adapted external `lean_is_scalar`, `ids.unbox`
the header's `lean_unbox` (`NatComparison.UnboxMember`: the external of `unboxEntry` or the body of
the inline-closure header), `ids.big` the header's external `lean_big_size_t_to_int`
(`bigSizeToIntEntry`), none of them the parameter `a` or the local `v`, and the identifiers of the
body separated (`NatToIntClight.Identifiers.Separated`). -/
structure Slice (program : CheckedProgram) (ids : Identifiers) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  isScalarMember :
    (ids.isScalar, .function (AdaptedHeader.isScalarFundef NatComparison.objectPointer)) ∈
      program.input.definitions
  unboxMember : NatComparison.UnboxMember program ids.unbox
  bigMember :
    (ids.big, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context bigSizeToIntEntry.spec)) ∈
      program.input.definitions
  separated : ids.Separated
  isScalar_not_mem : ids.isScalar ∉ [ids.argument, ids.value]
  unbox_not_mem : ids.unbox ∉ [ids.argument, ids.value]
  big_not_mem : ids.big ∉ [ids.argument, ids.value]

/-- The identifiers of `lean_nat_to_int` in `LP64ClightContext.context`
(`identifiersIn_lp64`), at which `ToClight.natToIntDefinitions` defines it in every
program that certify lowers. -/
def lp64Identifiers : Identifiers where
  isScalar := LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName
  unbox := LP64ClightContext.sourceIdentifier NatCompareClight.unboxName
  big := LP64ClightContext.sourceIdentifier NatToIntClight.bigName
  argument := LP64ClightContext.sourceIdentifier "a"
  value := LP64ClightContext.sourceIdentifier "v"
  unboxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_unbox"
  bigTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_big"
  boundTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_bound"
  isScalarTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_is_scalar"

/-- `NatToIntClight.identifiersIn` succeeds at `LP64ClightContext.context` with
`lp64Identifiers`. -/
theorem identifiersIn_lp64 :
    NatToIntClight.identifiersIn LP64ClightContext.context = .ok lp64Identifiers :=
  rfl

/-- At `LP64ClightContext.context`, `ToClight.natToIntDefinitions` of a unit that declares
`lean_nat_to_int` (`ToClight.natToIntBody`) defines the external `lean_big_size_t_to_int` of
`bigSizeToIntEntry` and the Clight1 `lean_nat_to_int` at `lp64Identifiers`, the definitions of
`Slice` that the unit itself adds. -/
theorem natToIntDefinitions_lp64 {items : List Surface.ExternalItem}
    (body : ToClight.natToIntBody items = true) :
    ToClight.natToIntDefinitions LP64ClightContext.context items =
      .ok [(lp64Identifiers.big, .function
          (RuntimeHeaderClight.externalFundef LP64ClightContext.context bigSizeToIntEntry.spec)),
        (LP64ClightContext.sourceIdentifier NatToIntClight.symbol,
          .function (.internal (clight1NatToIntFunction NatComparison.objectPointer
            lp64Identifiers)))] := by
  rw [ToClight.natToIntDefinitions, body, identifiersIn_lp64]
  rfl

/-- The identifiers `lp64Identifiers` are separated and none of `lean_is_scalar`, `lean_unbox`
and `lean_big_size_t_to_int` is the parameter `a` or the local `v`. -/
theorem lp64Identifiers_separated : lp64Identifiers.Separated := by
  constructor <;> decide

/-- `Slice` at `lp64Identifiers` for every checked program with distinct definition names that
defines the adapted `lean_is_scalar`, the header's `lean_unbox` (`NatComparison.UnboxMember`) and the
external `lean_big_size_t_to_int` at their LP64 identifiers: the program facts of every program that
certify lowers with `lean_nat_to_int` (`natToIntDefinitions_lp64`), under the LP64 header and under
the inline-closure header. -/
theorem Slice.lp64 {program : CheckedProgram}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (isScalarMember :
      (lp64Identifiers.isScalar,
          .function (AdaptedHeader.isScalarFundef NatComparison.objectPointer)) ∈
        program.input.definitions)
    (unboxMember : NatComparison.UnboxMember program lp64Identifiers.unbox)
    (bigMember :
      (lp64Identifiers.big, .function
          (RuntimeHeaderClight.externalFundef LP64ClightContext.context bigSizeToIntEntry.spec)) ∈
        program.input.definitions) :
    Slice program lp64Identifiers :=
  { namesNodup, isScalarMember, unboxMember, bigMember
    separated := lp64Identifiers_separated
    isScalar_not_mem := by decide
    unbox_not_mem := by decide
    big_not_mem := by decide }

/-- The identifier of `lean_nat_to_int` in `slicesProgram`: `10`. -/
def functionIdentifier : Clight.Ident := .bit0 (.bit1 (.bit0 .one))

/-- A checked program with the slice at `NatToIntClight.sliceIdentifiers`: `lean_is_scalar` at
`1`, `lean_unbox` at `2`, `lean_big_size_t_to_int` at `3` and `lean_nat_to_int` at
`functionIdentifier`, and no composite type. -/
def slicesProgram : CheckedProgram where
  input :=
    { compositeTypes := []
      definitions :=
        [(NatToIntClight.sliceIdentifiers.isScalar,
            .function (AdaptedHeader.isScalarFundef NatComparison.objectPointer)),
          (NatToIntClight.sliceIdentifiers.unbox, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context unboxEntry.spec)),
          (NatToIntClight.sliceIdentifiers.big, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context bigSizeToIntEntry.spec)),
          (functionIdentifier, .function (.internal
            (clight1NatToIntFunction NatComparison.objectPointer
              NatToIntClight.sliceIdentifiers)))]
      publicNames := [functionIdentifier]
      main := functionIdentifier }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- `slicesProgram` has the slice at `NatToIntClight.sliceIdentifiers`. -/
theorem slice_slicesProgram : Slice slicesProgram NatToIntClight.sliceIdentifiers where
  namesNodup := by decide
  isScalarMember := .head _
  unboxMember := .external (.tail _ (.head _))
  bigMember := .tail _ (.tail _ (.head _))
  separated := NatToIntClight.sliceIdentifiers_separated
  isScalar_not_mem := by decide
  unbox_not_mem := by decide
  big_not_mem := by decide

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ids : Identifiers}

/--
The heap branch: the call of the Clight1 `lean_nat_to_int` in the concrete model under the slice,
on a pointer at offset zero, at a runtime that includes the adapted `lean_is_scalar`: from
`memory`, the call from every caller frame runs back to the caller, which executes `skip` with
the pointer in the temporary, in a memory that preserves every block of `memory`. The traces do
not depend on the caller frame.
-/
theorem heap_callReturn (slice : Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (block : Block) (memory : Memory.State) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (clight1NatToIntFunction NatComparison.objectPointer ids))
            [.pointer block Offset.zero]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target (.pointer block Offset.zero)) finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (clight1NatToIntFunction NatComparison.objectPointer ids) [.pointer block Offset.zero] memory
      (by simpa [clight1NatToIntFunction] using slice.separated.argument_ne_value)
      (fun _ member => by
        rw [List.mem_singleton.1 member]
        exact .pointer _ _)
      rfl
  obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  let isScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      slice.isScalarMember locals (entry.localAbsent slice.isScalar_not_mem)
  obtain ⟨finalMemory, freeLocals, preservation⟩ :=
    Memory.functionEntry_freeLocals program runtime entry
  exact ⟨finalMemory, preservation, NatToIntClight.clight1_natToInt_heap_steps entry
    (fun _ => read.evaluation) rfl rfl isScalarFunction.evaluation isScalarFunction.findFunction
    (isScalar.call (.heap (by decide))) rfl freeLocals⟩

/--
The scalar branches: the call of the Clight1 `lean_nat_to_int` in the concrete model under the
slice, on the tagged word of `n < 2 ^ 63`, at a runtime that includes the adapted
`lean_is_scalar` and the contracts of the layer at a ghost `ghost` with the frame law: from
`memory`, the call from every caller frame runs back to the caller, which executes `skip` with
`result` in the temporary, in a memory that preserves every block of `memory`, with traces that
do not depend on the caller frame. Below `2 ^ 31` the result is the argument. From `2 ^ 31` on,
when the contract of `lean_big_size_t_to_int` admits a call on the word of `n` in every memory that
preserves the blocks of `memory` (`admits`), the result is the pointer to a fresh block, at or
beyond the frontier of `memory` and below the final frontier, that the ghost reads as `n` in the
final memory, with the count 1 in its writable `m_rc` field (`lean_alloc_mpz`, kept by the return).
-/
theorem tagged_callReturn (slice : Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf layerRegistry runtime ghost) (framed : ghost.Framed)
    {n : Nat} (fits : n < 2 ^ 63) (memory : Memory.State)
    (admits : 2 ^ 31 ≤ n → ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ∃ result finalMemory, BigSizeToInt ghost [.long (UInt64.ofNat n)] later result finalMemory) :
    ∃ (result : Value) (finalMemory : Memory.State), memory.PreservesExistingBlocks finalMemory ∧
      (n < 2 ^ 31 → result = .long (taggedWord n)) ∧
      (2 ^ 31 ≤ n → ∃ block : Block, result = .pointer block Offset.zero ∧
        memory.nextBlock.toNat ≤ block.toNat ∧ block.toNat < finalMemory.nextBlock.toNat ∧
        ghost.mpzOf finalMemory block = some (n : Int) ∧
        DecRef.CountAt finalMemory block Offset.zero 1 ∧
        finalMemory.validAccess .int32 block 0 .writable = true) ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (clight1NatToIntFunction NatComparison.objectPointer ids))
            [.long (taggedWord n)]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target result) finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (clight1NatToIntFunction NatComparison.objectPointer ids) [.long (taggedWord n)] memory
      (by simpa [clight1NatToIntFunction] using slice.separated.argument_ne_value)
      (fun _ member => by
        rw [List.mem_singleton.1 member]
        exact .pointer _ _)
      rfl
  obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  obtain ⟨valueBlock, valueLookup⟩ :=
    entry.variableLookup (identifier := ids.value) (type := ScalarClight.uint64Type)
      (List.mem_singleton_self _)
  let isScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      slice.isScalarMember locals (entry.localAbsent slice.isScalar_not_mem)
  obtain ⟨_, unboxMember, unboxTyped, unboxMemory, unboxPreservation, _, unboxSteps⟩ :=
    slice.unboxMember.callReturn (contracts.mono mem_layerRegistry_of_mem_registry) (taggedWord n)
      bodyMemory
  rw [OfNat.taggedWord_shiftRight fits] at unboxSteps
  let unbox :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      unboxMember locals (entry.localAbsent slice.unbox_not_mem)
  have byValue : ClightSemantics.ByValueType ScalarClight.uint64Type := .long _ _
  have entryInvariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  have invariant := entryInvariant.ofPreservesExistingBlocks unboxPreservation
  obtain ⟨storedMemory, assignment⟩ :=
    (Memory.LocalAllocationInvariant.toStoresAvailable (program := program) (runtime := runtime)
      invariant).scalar (value := .long (UInt64.ofNat n)) byValue valueLookup
  have valueFresh : ¬ memory.validBlock valueBlock :=
    Memory.functionEntry_blocksOfLocalsFresh program runtime entry (valueBlock, 0, _)
      (List.mem_map.mpr ⟨(ids.value, (valueBlock, _)),
        (locals.elementsLookup ids.value (valueBlock, _)).mpr valueLookup, rfl⟩)
  have storedPreservation : memory.PreservesExistingBlocks storedMemory :=
    ((Memory.functionEntry_preservesExistingBlocks program runtime entry).trans
      unboxPreservation).assignLocation valueFresh assignment
  have storedInvariant :=
    Memory.LocalAllocationInvariant.assign (runtime := runtime) invariant assignment
  have valueRead : ∀ later : ClightSemantics.TempEnvironment (clightModel program runtime),
      ClightSemantics.EvalExpr (clightModel program runtime) locals later storedMemory
        (.variable ids.value ScalarClight.uint64Type) (.long (UInt64.ofNat n)) :=
    fun _ => .lvalue (.local valueLookup)
      ((byValueAssignment program runtime).byValueReadback byValue (fun _ => rfl) assignment)
  obtain ⟨wordSize, wordSizeComparison, wordSizeTrue⟩ :
      ∃ wordSize, (clightModel program runtime).binary .equal
          ((clightModel program runtime).sizeValue
            ((clightModel program runtime).sizeOf (.pointer .void Clight.noAttr)))
          ScalarClight.uint64Type ((clightModel program runtime).intValue (UInt32.ofNat 8))
          ScalarClight.signedIntType storedMemory = some wordSize ∧
        (clightModel program runtime).boolValue wordSize ScalarClight.signedIntType storedMemory =
          some true :=
    ⟨_, rfl, rfl⟩
  have testValue : (clightModel program runtime).boolValue
      (Scalar.valueOfBool (FixedWord.unsignedLessEqual (UInt64.ofNat n) (UInt64.ofNat 2147483647)))
      ScalarClight.signedIntType storedMemory = some (decide (n < 2 ^ 31)) := by
    rw [unsignedLessEqual_ofNat (by omega)]
    generalize decide (n < 2 ^ 31) = answer
    cases answer <;> rfl
  have injective : locals.BlocksInjective :=
    Memory.functionEntry_localBlocksInjective program runtime entry
  by_cases small : n < 2 ^ 31
  · rw [decide_eq_true small] at testValue
    obtain ⟨finalMemory, freeLocals⟩ :=
      Memory.LocalAllocationInvariant.freeLocalsExists (runtime := runtime) storedInvariant
        injective
    have different : valueBlock ≠ read.block := fun same =>
      slice.separated.argument_ne_value (injective read.lookup valueLookup same.symm)
    have argumentRead : ∀ later : ClightSemantics.TempEnvironment (clightModel program runtime),
        ClightSemantics.EvalExpr (clightModel program runtime) locals later storedMemory
          (.variable ids.argument NatComparison.objectPointer) (.long (taggedWord n)) :=
      fun _ => .lvalue (.local read.lookup)
        (Memory.assign_preserves_other_dereference different assignment
          ((unboxPreservation.dereferenceLocation (entryInvariant.blockValid read.lookup) _ _ _
            ).symm.trans read.dereference))
    exact ⟨_, finalMemory,
      storedPreservation.freeList (Memory.functionEntry_blocksOfLocalsFresh program runtime entry)
        freeLocals,
      fun _ => rfl, fun big => absurd small (Nat.not_lt.mpr big),
      NatToIntClight.clight1_natToInt_scalar_steps
        (test := Scalar.valueOfBool
          (FixedWord.unsignedLessEqual (UInt64.ofNat n) (UInt64.ofNat 2147483647)))
        entry (fun _ => read.evaluation) rfl rfl isScalarFunction.evaluation
        isScalarFunction.findFunction
        (isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd n)))
        rfl rfl (unboxTyped ▸ unbox.evaluation) unbox.findFunction unboxTyped unboxSteps valueLookup
        rfl assignment
        wordSizeComparison wordSizeTrue rfl valueRead rfl
        (bigExternal := bigSizeToIntEntry.external)
        (.inl ⟨testValue, rfl, rfl, argumentRead⟩) rfl freeLocals⟩
  · rw [decide_eq_false small] at testValue
    have large : 2 ^ 31 ≤ n := Nat.not_lt.mp small
    obtain ⟨_, _, rule⟩ := admits large storedMemory storedPreservation
    obtain ⟨result, returnMemory, rule, call⟩ :=
      contracts.outcome bigSizeToIntEntry_mem_layerRegistry rule
    obtain ⟨w, argumentsEq, -, -, rfl, transition, reading, -, count, writable⟩ := rule
    simp only [List.cons.injEq, Value.long.injEq, and_true] at argumentsEq
    subst argumentsEq
    let big :=
      (Laws.globalEnvironment program runtime storedMemory).resolveFunctionMember slice.namesNodup
        slice.bigMember locals (entry.localAbsent slice.big_not_mem)
    obtain ⟨finalMemory, freeLocals⟩ :=
      Memory.LocalAllocationInvariant.freeLocalsExists (runtime := runtime)
        (storedInvariant.ofPreservesExistingBlocks transition.preservesExistingBlocks) injective
    have notFreed : ∀ range ∈ (clightModel program runtime).blocksOfLocals locals,
        storedMemory.nextBlock ≠ range.1 := by
      intro range member same
      obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
      exact unboxMemory.validBlock_ne_nextBlock _ (invariant.blockValid lookup)
        (same.symm.trans (Memory.nextBlock_assignLocation assignment))
    refine ⟨_, finalMemory,
      (storedPreservation.trans transition.preservesExistingBlocks).freeList
        (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) freeLocals,
      fun smaller => absurd smaller small,
      fun _ => ⟨storedMemory.nextBlock, rfl, storedPreservation.frontierMonotone, ?_, ?_, ?_, ?_⟩,
      NatToIntClight.clight1_natToInt_scalar_steps
        (test := Scalar.valueOfBool
          (FixedWord.unsignedLessEqual (UInt64.ofNat n) (UInt64.ofNat 2147483647)))
        entry (fun _ => read.evaluation) rfl rfl isScalarFunction.evaluation
        isScalarFunction.findFunction
        (isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd n)))
        rfl rfl (unboxTyped ▸ unbox.evaluation) unbox.findFunction unboxTyped unboxSteps valueLookup
        rfl assignment
        wordSizeComparison wordSizeTrue rfl valueRead rfl
        (.inr ⟨testValue, rfl, ⟨_, big.evaluation, big.findFunction⟩, rfl, _, call⟩) rfl
        freeLocals⟩
    · rw [Memory.State.nextBlock_freeList freeLocals]
      exact transition.freshBlockValid
    · rw [framed.agrees (returnMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals), reading,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    · unfold DecRef.CountAt
      rw [← (returnMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals).load]
      exact count
    · rw [← (returnMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals).validAccess .int32 0
        .writable]
      exact writable

/-- A primitive step of `Int.ofNat` is the step `intOfNat`: on one value `va` that represents a
`Nat` `n` (`NatRep`), with the state and result of `IntOfNatResult`; the other constructors name
another function (`row`: no header row has the name `Int.ofNat`; `cAlias`: the name is its own
canonical name; `uintToNat`, `uintOfNat`, `intOfInt`: no scalar conversion has the name; every
other constructor has a fixed name, or a name `kind.f` of a scalar kind `kind`, decided by cases on
the kind, as for `uintOfBitVec`). -/
theorem _root_.CertiLean.Source.Model.Prim.intOfNat_inv
    {arguments : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim ``Int.ofNat arguments state finalState result) :
    ∃ va n, arguments = [va] ∧ Source.Model.NatRep state n va ∧
      Source.Model.IntOfNatResult state n va finalState result := by
  generalize named : ``Int.ofNat = name at step
  cases step with
  | intOfNat representation outcome => exact ⟨_, _, rfl, representation, outcome⟩
  | row call =>
    subst named
    exact absurd (Source.Model.rowCall?_mem call) (by decide +kernel)
  | cAlias aliased ne _ =>
    subst named aliased
    exact absurd (by decide +kernel) ne
  | uintToNat kind =>
    subst named
    exact absurd (Source.ScalarKind.mem_narrowToNatNames kind) (by decide +kernel)
  | uintOfNat kind =>
    subst named
    exact absurd (Source.ScalarKind.ofNatName_mem kind) (by decide +kernel)
  | intOfInt kind =>
    subst named
    exact absurd (Source.ScalarKind.ofIntName_mem kind) (by decide +kernel)
  | intArith => exact absurd named (Source.Model.IntOp.name_ne (by decide +kernel))
  | _ =>
    first
      | exact absurd named (by decide)
      | (subst named
         cases ‹Source.ScalarKind› <;> exact absurd ‹_ = ``Int.ofNat› (by decide +kernel))

/--
**`lean_nat_to_int` refines the source `Int.ofNat` under every invariant that the call keeps.**
Under the slice, at a runtime that includes the adapted `lean_is_scalar` and the contracts of the
layer (`lean_unbox` and `lean_big_size_t_to_int`) at a ghost `ghost` with the frame law, a source
step of `Int.ofNat` (`Source.Model.Prim.intOfNat`) from `state` to `finalState` with the result
`result` has a `ClightCallRunAt good` of the Clight1 `lean_nat_to_int` (lean.h:1977-1987), for every
invariant `good` of the world, the source state and the memory such that:
* `keeps`: the call keeps `good` when the step keeps the state (an argument below `2 ^ 31` or an
  MPZ object): `good` at a world that `AllocationStateRelation` relates to a memory gives `good` at
  every world that extends it and at every memory that preserves the blocks of that memory;
* `admits`: when the step allocates the MPZ object of a tagged `n` in `[2 ^ 31, 2 ^ 63)`, the
  contract of `lean_big_size_t_to_int` admits a call on the word of `n` in every memory that
  preserves the blocks of a memory where `good` holds;
* `grows`: then `good` holds at the final state at every world that extends the world by one
  source address mapped to a block that the ghost reads as `n` and whose writable `m_rc` field
  holds the count 1, in every memory that preserves the blocks.
`clightCallRunAt_mpzTied` is the instance at the memory-reading invariant `MpzTied`, where the
three premises hold.
-/
theorem clightCallRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slice : Slice program ids) (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {ghost : MpzGhost} (contracts : ContractLayer.IncludesOf layerRegistry runtime ghost)
    (framed : ghost.Framed) {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (admits : ∀ ⦃n : Nat⦄, 2 ^ 31 ≤ n → n < Source.Model.bound →
      finalState = (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → memory.PreservesExistingBlocks laterMemory →
            ∃ bigResult bigMemory,
              BigSizeToInt ghost [.long (UInt64.ofNat n)] laterMemory bigResult bigMemory)
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (grows : ∀ ⦃n : Nat⦄, 2 ^ 31 ≤ n → n < Source.Model.bound →
      finalState = (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → allocation.Extends laterAllocation →
            laterAllocation.sourceNext = allocation.sourceNext + 1 →
              memory.PreservesExistingBlocks laterMemory →
                ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) =
                  some (n : Int) →
                DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                  Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  good laterAllocation finalState laterMemory)
    (step : Source.Model.Prim ``Int.ofNat [va] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds
      (clight1NatToIntFunction NatComparison.objectPointer ids) resultTyped [va] state finalState
      result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid relatedArguments _
  obtain ⟨_, n, ⟨⟩, representation, outcome⟩ := Source.Model.Prim.intOfNat_inv step
  obtain ⟨x, rfl, relatedX⟩ :
      ∃ x, argumentValues = [x] ∧ allocation.ValueRelation va x := by
    cases relatedArguments with
    | cons relatedX rest =>
        cases rest
        exact ⟨_, rfl, relatedX⟩
  have boundEq : Source.Model.bound = 2 ^ 63 := rfl
  have relatedResult := relatedX
  rcases outcome with ⟨range, rfl, rfl⟩ | ⟨large, small, rfl, rfl⟩
  · rcases representation with ⟨fits, rfl⟩ | ⟨_, address, _, rfl, -, -⟩
    · have smaller : n < 2 ^ 31 := range.resolve_right (by omega)
      obtain ⟨representationX, -⟩ := relatedX
      cases representationX
      obtain ⟨resultValue, finalMemory, preservation, smallResult, -, traces, run⟩ :=
        tagged_callReturn slice isScalar contracts framed (by omega) memory
          (fun large => absurd smaller (Nat.not_lt.mpr large))
      obtain ⟨laterAllocation, extension, -, laterRelation⟩ :=
        relation.preserveTarget preservation
      refine ⟨resultValue, finalMemory, laterAllocation, traces,
        run caller temporary callerLocals callerTemps continuation, extension,
        preservation.preservesReservedBlocks valid, laterRelation,
        keeps relation holds extension preservation, ?_, typed⟩
      rw [smallResult smaller]
      exact relatedResult.transport extension
    · obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp relatedX
      obtain ⟨finalMemory, preservation, traces, run⟩ :=
        heap_callReturn slice isScalar (allocation.embedding address) memory
      obtain ⟨laterAllocation, extension, -, laterRelation⟩ :=
        relation.preserveTarget preservation
      exact ⟨_, finalMemory, laterAllocation, traces,
        run caller temporary callerLocals callerTemps continuation, extension,
        preservation.preservesReservedBlocks valid, laterRelation,
        keeps relation holds extension preservation, relatedResult.transport extension, typed⟩
  · rcases representation with ⟨-, rfl⟩ | ⟨atLeast, -⟩
    · obtain ⟨representationX, -⟩ := relatedX
      cases representationX
      obtain ⟨resultValue, finalMemory, preservation, -, bigResult, traces, run⟩ :=
        tagged_callReturn slice isScalar contracts framed (by omega) memory
          (fun _ _ preserved => admits large small rfl relation holds preserved)
      obtain ⟨block, rfl, above, below, reading, count, writable⟩ := bigResult large
      have notReserved : ¬ reserved block := fun reservedBlock => by
        have stale := valid block reservedBlock
        unfold Memory.State.validBlock at stale
        omega
      obtain ⟨laterAllocation, extension, laterNext, mapped, laterRelation, allocated⟩ :=
        relation.allocateFresh preservation above below notReserved
          (CertiLean.Runtime.HeapObject.initialMPZ n)
          (CertiLean.Runtime.HeapObject.initialMPZ_valid n)
          (fun _ _ _ => by simp [CertiLean.Runtime.HeapObject.initialMPZ])
      exact ⟨_, finalMemory, laterAllocation, traces,
        run caller temporary callerLocals callerTemps continuation, extension,
        preservation.preservesReservedBlocks valid, laterRelation,
        grows large small rfl relation holds extension laterNext preservation
          (by rw [mapped]; exact reading) (by rw [mapped]; exact count)
          (by rw [mapped]; exact writable),
        allocated, typed⟩
    · omega

/-- After a frame-preserving step the entry blocks are still valid. Route satisfiability
therefore supplies the large result of the unsigned conversion for any route ghost. -/
theorem admits_route {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry]
    {projectionIds : ProjectionHeaderClight.Identifiers} {state : CertiLean.Runtime.State}
    {n : Nat} (large : 2 ^ 31 ≤ n) (small : n < Source.Model.bound)
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory laterMemory : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (tied : MpzTied ghost entry allocation state memory)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    ∃ bigResult bigMemory,
      BigSizeToInt ghost [.long (UInt64.ofNat n)] laterMemory
        bigResult bigMemory := by
  have boundEq : Source.Model.bound = 2 ^ 63 := rfl
  have word : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have valid : ∀ ⦃address : SourceAddress⦄, address < entry.sourceNext →
      laterMemory.validBlock (entry.embedding address) := by
    intro address below
    rw [← tied.1.toBlock_eq below]
    refine preserved.validBlock ?_
    unfold Memory.State.validBlock
    rw [relation.targetNext_eq]
    exact allocation.embedding.maps_below (Nat.lt_of_lt_of_le below tied.1.sourceBound)
  obtain ⟨result, finalMemory, allocated⟩ :=
    (route.satisfiable valid).allocates ((UInt64.ofNat n).toNat : Int)
  exact ⟨result, finalMemory, _, rfl, by rw [word]; exact large, by rw [word]; omega, allocated⟩

/--
The premise `admits` of `clightCallRunAt` at the memory-reading invariant
`MpzTied (MpzGhost.withWord entry entryHeap) entry`: from a memory related to the source state
where the tie holds, every memory that preserves its blocks has an admitted call of
`lean_big_size_t_to_int` on the word of every `n` in `[2 ^ 31, 2 ^ 63)`
(`Contract.withWord_admits`: the blocks of the entry world are blocks of the world, which the
relation makes valid).
-/
theorem admits_mpzTied {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    {projectionIds : ProjectionHeaderClight.Identifiers} {state : CertiLean.Runtime.State}
    {n : Nat} (large : 2 ^ 31 ≤ n) (small : n < Source.Model.bound)
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory laterMemory : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (tied : MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    ∃ bigResult bigMemory,
      BigSizeToInt (MpzGhost.withWord entry entryHeap) [.long (UInt64.ofNat n)] laterMemory
        bigResult bigMemory :=
  admits_route large small relation tied preserved

/-- The conversion preserves the memory tie for every framed route with allocation,
including a headed table of digits. The fresh block reads the converted integer. -/
theorem clightCallRunAt_route (slice : Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {entry : BlockAllocation}
    {ghost : MpzGhost} [route : ghost.Route entry]
    (contracts : ContractLayer.IncludesOf layerRegistry runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim ``Int.ofNat [va] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (MpzTied ghost entry) program runtime
      projectionIds (clight1NatToIntFunction NatComparison.objectPointer ids) resultTyped [va]
      state finalState result := by
  have framed := route.framed
  have embeddedValid : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃memory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        ∀ ⦃address : SourceAddress⦄, address < allocation.sourceNext →
          memory.validBlock (allocation.embedding address) := by
    intro _ allocation _ relation _ below
    unfold Memory.State.validBlock
    rw [relation.targetNext_eq]
    exact allocation.embedding.maps_below below
  refine clightCallRunAt slice isScalar contracts framed
    (by
      intro _ large small _ _ _ _ _ relation tied preserved
      exact admits_route large small relation tied preserved)
    (MpzTied.of_preservesExistingBlocks framed) ?_ step typed
  · intro n _ _ allocates _ allocation laterAllocation _ _ relation tied extension laterNext
      preserved reading _ _
    subst allocates
    refine ⟨tied.1.trans extension,
      MpzGhost.Ties.of_mpzGrown tied.2 (fun _ _ found => relation.heapAddressBelow found)
        relation.sourceNext_eq extension (MpzGrown.allocate _ _) (fun _ below => ?_)
        (fun address object value above laterBelow found payload => ?_)⟩
    · exact framed.agrees (preserved.agrees _ (embeddedValid relation below))
    · have fresh : address = state.next := by
        rw [relation.sourceNext_eq]
        rw [laterNext] at laterBelow
        exact Nat.le_antisymm (Nat.le_of_lt_succ laterBelow) above
      subst fresh
      rw [CertiLean.Runtime.State.allocate_lookup] at found
      cases found
      cases payload
      rw [← relation.sourceNext_eq] at reading
      exact reading

/--
**The non-vacuity of `clightCallRunAt`: its premises hold at the ghost of the route.** At the
memory-reading invariant `MpzTied (MpzGhost.withWord entry entryHeap) entry` (the invariant of the
`Int.ofNat` route, which holds at the entry, `MpzGhost.withWord_mpzTied`) and the ghost
`MpzGhost.withWord entry entryHeap` (which has the frame law, `MpzGhost.withWord_framed`), every
source step of `Int.ofNat` has a `ClightCallRunAt` of `lean_nat_to_int`: the call keeps the
invariant (`MpzTied.of_preservesExistingBlocks`), the contract of `lean_big_size_t_to_int` admits
the call on every word of the domain (`admits_mpzTied`), and the tie carries across the fresh MPZ
object (`MpzGhost.Ties.of_mpzGrown` at `MpzGrown.allocate`: the old blocks are read as before, the
fresh block as `n`). The runtime
premise holds at the contract layer over every runtime (`ContractLayer.includesOf_extend`).
-/
theorem clightCallRunAt_mpzTied (slice : Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {entry : BlockAllocation}
    {entryHeap : CertiLean.Runtime.Heap}
    (contracts : ContractLayer.IncludesOf layerRegistry runtime (MpzGhost.withWord entry entryHeap))
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim ``Int.ofNat [va] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds (clight1NatToIntFunction NatComparison.objectPointer ids) resultTyped [va]
      state finalState result :=
  clightCallRunAt_route slice isScalar contracts step typed

/-- The Clight function of `Int.ofNat` over the identifiers `ids`: every name whose canonical name
(`Source.canonical`) is `Int.ofNat` maps to the Clight1 `lean_nat_to_int`, and no other name maps
to a function. -/
def functions (ids : Identifiers) : Lean.Name → Option Clight.Function :=
  fun name => if Source.canonical name = ``Int.ofNat then
    some (clight1NatToIntFunction NatComparison.objectPointer ids) else none

/--
**`Int.ofNat` refines on the call route under every invariant at which its calls run.** For every
invariant `good` such that every typed source step of `Int.ofNat` has a `ClightCallRunAt good` of
the Clight1 `lean_nat_to_int` at the identifiers `ids` (`run`), and every module `P` that declares
no name whose canonical name is `Int.ofNat` (`undeclared`), the typed calls of the modeled externs
(`Source.Model.prim`) refine over `functions ids` under `good` (`CallsRefineAt`): a call of
`Int.ofNat`, or of another constant with its C function (`Source.Model.Prim.toCanonical`), keeps
the locals of the caller, and `run` runs it on Clight. `callsRefineAt_prim` is the instance at the
memory-reading invariant (`clightCallRunAt_mpzTied`).
-/
theorem callsRefineAt_prim_of
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (run : ∀ {resultTyped : CertiLean.Runtime.Value → Prop}
      {va result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State},
      Source.Model.Prim ``Int.ofNat [va] state finalState result → resultTyped result →
        ClightCallRunAt good program runtime projectionIds
          (clight1NatToIntFunction NatComparison.objectPointer ids) resultTyped [va] state
          finalState result)
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``Int.ofNat) :
    CallsRefineAt good program runtime projectionIds P (functions ids) Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  unfold functions at mapped
  split at mapped
  case isFalse => cases mapped
  case isTrue named =>
    cases mapped
    have step : Source.Model.Prim ``Int.ofNat arguments state finalState result := by
      rw [← named]
      exact Source.Model.Prim.toCanonical call
    obtain ⟨va, n, rfl, _, outcome⟩ := Source.Model.Prim.intOfNat_inv step
    refine ⟨?_, run step ?_⟩
    · rcases outcome with ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> exact fun _ => rfl
    · rintro ⟨d, member, declared⟩
      exact (undeclared d member (by rw [declared]; exact named)).elim

/--
**`Int.ofNat` refines on the call route under the memory-reading invariant.** For identifiers
`ids` under the slice of `program`, at a runtime that includes the adapted `lean_is_scalar` and
the contracts of the layer at the ghost `MpzGhost.withWord entry entryHeap`, and every module `P`
that declares no name whose canonical name is `Int.ofNat` (`undeclared`), the typed calls of the
modeled externs (`Source.Model.prim`) refine over `functions ids` under
`MpzTied (MpzGhost.withWord entry entryHeap) entry` (`CallsRefineAt`): `callsRefineAt_prim_of` at
`clightCallRunAt_mpzTied`, which runs every call on Clight, including the branch that allocates an
MPZ object.
-/
theorem callsRefineAt_prim (slice : Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {entry : BlockAllocation}
    {entryHeap : CertiLean.Runtime.Heap}
    (contracts : ContractLayer.IncludesOf layerRegistry runtime (MpzGhost.withWord entry entryHeap))
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``Int.ofNat) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds P (functions ids) Source.Model.prim :=
  callsRefineAt_prim_of
    (fun step typed => clightCallRunAt_mpzTied slice isScalar contracts step typed) undeclared

end Concrete

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntOfNat
