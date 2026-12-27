/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.ArithBig
public import CertiLean.Contract.Rows.Int.Division

/-!
# `lean_int_div`, `lean_int_mod`, `lean_int_ediv` and `lean_int_emod` under the contracts

The Clight1 bodies of the four division functions of `lean.h` (`IntArithClight.Division`) return
the operation's `Int` in the reading of the ghost of the contracts of `Contract.IntArith`
(`MpzGhost.intOf`), for the four operations at once:

* `division_heap_callReturn`: on a heap argument (`NatArithBig.HeapPair`) where the call builds
  its result (`Contract.IntArith.effect`), the instance of `heap_callReturnInt` at the body of
  each division function returns `op.contract.apply a b` (`CallReturnsInt`).
* `division_small_callReturn`: on two small arguments with a small result the fast path returns
  the scalar object (`IntArith.computes_intDivision_small`), with no contract.
* `division_overflow_callReturn`: the quotients of `-2 ^ 31` by `-1` on two small arguments are
  `2 ^ 31`, which is not small: the fast path runs to `lean_int64_to_int`
  (`IntArith.reach_intDivision`), which calls `lean_big_int64_to_int` under its contract
  (`int64ToInt_big_callReturn`).
* `DivisionTargets.callReturn`: in every program with the call targets of the three
  (`DivisionTargets`), every pair of arguments that the ghost reads as `Int`s, where the call
  builds its result, takes one of these paths: two small arguments have a small result or are a
  quotient of `-2 ^ 31` by `-1` (`IntArith.apply_small_or_overflow`); every other pair is a
  `HeapPair`.
* `division_callReturn`: the same with no target for `lean_big_int64_to_int`, on the pairs that
  are not a quotient of `-2 ^ 31` by `-1`.

One run is not covered. A big first argument of a remainder by the tagged zero is returned
itself with one more reference (`Effect.remainder`, the retaining branch of
`Contract.IntArith.Returns`), which `CallReturnsInt` does not state: that result is not a fresh
block, and the store of its count changes a block of the memory, which
`Memory.State.PreservesExistingBlocks` excludes.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntArithBig

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.IntArithClight (Identifiers DivisionIdentifiers Division
  clight1Int64ToIntFunction)
open CertiLean.Source.Model (IntSmall intPayload)
open CertiLean.Tactic.Header.NatArithBig (HeapPair)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_int_div`, `lean_int_mod`, `lean_int_ediv` and `lean_int_emod` on a heap argument,
under the contract of the slow path.** For each `op`, in every program whose `lean_is_scalar` at
`ids.isScalar` is the adapted external and whose `big` is the external of the contract of the
runtime function `big op.contract` of `Contract.IntArith.family` (`ExternalTarget`s), at every
runtime that includes the adapted `lean_is_scalar` and the contracts of the family at a ghost
`ghost` with the frame law, the Clight1 function of `op` with duplicate-free parameter and local
variable names, called from `memory` on a `HeapPair` `x` and `y` on which the slow path builds its
result, and where every memory that preserves the blocks of `memory` is one at which the ghost
admits the contracts and reads `x` as `a` and `y` as `b`, returns a value that the ghost reads in
the final memory as `op.contract.apply a b` (`CallReturnsInt`), the zero divisor included. -/
theorem division_heap_callReturn (op : Division) {ids : Identifiers} {d : DivisionIdentifiers}
    {headerIds : InlineHeaderClight.Identifiers} {big : Clight.Ident}
    (names_nodup : (ids.first :: ids.second :: (op.variables d).map Prod.fst).Nodup)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big) big
      (Contract.IntArith.family.entry (.big op.contract)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} (heap : HeapPair x y)
    (built : op.contract.effect x y = .built) {a b : Int} (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧ ghost.intOf later x = some a ∧
        ghost.intOf later y = some b) :
    CallReturnsInt program runtime ghost (op.function (objectPointer headerIds) ids d big) [x, y]
      memory (op.contract.apply a b) :=
  heap_callReturnInt op.contract (function := op.function (objectPointer headerIds) ids d big) rfl
    rfl rfl names_nodup isScalarTarget bigTarget isScalar contracts framed heap built memory reads

/-- **The four division functions on two small `Int`s with a small result.** Under the premises
of `IntArith.computes_intDivision_small`, the call from every memory returns the scalar object of
`op.contract.apply a b` in a memory that preserves the blocks, which every ghost reads as that
`Int` (`CallReturnsInt`); no contract is called. -/
theorem division_small_callReturn (op : Division) {ids : Identifiers} {d : DivisionIdentifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (names_nodup : (ids.first :: ids.second :: (op.variables d).map Prod.fst).Nodup)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (readerTarget : CallTarget program (op.function (objectPointer headerIds) ids d big)
      (op.reader ids d)
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary op.readType))
    (unboxCall : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary op.readType) scalarUnbox (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program (op.function (objectPointer headerIds) ids d big)
      ids.int64ToInt (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (zeroBoxTarget : op.quotient = true →
      CallTarget program (op.function (objectPointer headerIds) ids d big) ids.box
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) (ghost : MpzGhost) {a b : Int}
    (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (resultSmall : IntSmall (op.contract.apply a b)) (memory : Memory.State) :
    CallReturnsInt program runtime ghost (op.function (objectPointer headerIds) ids d big)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))] memory
      (op.contract.apply a b) := by
  obtain ⟨finalMemory, preservation, run⟩ :=
    (IntArith.computes_intDivision_small op boxIds names_nodup isScalarTarget readerTarget
      unboxCall int64ToIntTarget boxTarget zeroBoxTarget boxPointer isScalar firstSmall
      secondSmall resultSmall).callReturn memory
  exact ⟨_, finalMemory, preservation,
    Contract.IntArith.intOf_tagged ghost finalMemory resultSmall,
    fun large => absurd resultSmall large, run⟩

/-- **The quotients of `-2 ^ 31` by `-1`, under the contract of `lean_big_int64_to_int`.** For
`lean_int_div` and `lean_int_ediv` (`op.quotient`), under the premises of
`IntArith.reach_intDivision`, with `lean_int64_to_int` at `ids.int64ToInt` the Clight1
`clight1Int64ToIntFunction` whose `lean_big_int64_to_int` at `ids.bigInt64ToInt` is the external
of its contract (`int64ToInt_big_callReturn`), at a runtime that includes the contracts of
`Contract.IntArith.family` at a ghost with the frame law, the call of the Clight1 function of `op`
from `memory` on the scalar objects of `-2 ^ 31` and `-1`, where the ghost admits the contracts in
every memory that preserves the blocks of `memory`, returns a fresh block that the ghost reads in
the final memory as `op.contract.apply (-2 ^ 31) (-1)`, which is `2 ^ 31` (`CallReturnsInt`): the
fast path reads both arguments and stops at `lean_int64_to_int` of the word of `2 ^ 31`
(`IntArith.reach_intDivision`), which is not small, so `lean_int64_to_int` calls
`lean_big_int64_to_int`. -/
theorem division_overflow_callReturn (op : Division) {ids : Identifiers}
    {d : DivisionIdentifiers} {headerIds : InlineHeaderClight.Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident} (quotient : op.quotient = true)
    (names_nodup : (ids.first :: ids.second :: (op.variables d).map Prod.fst).Nodup)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (readerTarget : CallTarget program (op.function (objectPointer headerIds) ids d big)
      (op.reader ids d)
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary op.readType))
    (unboxCall : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary op.readType) scalarUnbox (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program (op.function (objectPointer headerIds) ids d big)
      ids.int64ToInt (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (bigInt64ToIntTarget : ExternalTarget program
      (clight1Int64ToIntFunction (objectPointer headerIds) ids) ids.bigInt64ToInt
      (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
      (objectPointer headerIds) Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) (memory : Memory.State)
    (admitted : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later) :
    CallReturnsInt program runtime ghost (op.function (objectPointer headerIds) ids d big)
      [.long (taggedWord (intPayload (-2 ^ 31))), .long (taggedWord (intPayload (-1)))] memory
      (op.contract.apply (-2 ^ 31) (-1)) := by
  have firstSmall : IntSmall (-2 ^ 31) := by unfold IntSmall; omega
  have secondSmall : IntSmall (-1) := by unfold IntSmall; omega
  have value : op.contract.apply (-2 ^ 31) (-1) = 2 ^ 31 := by
    cases op <;> first | exact absurd quotient (by decide) | rfl | decide
  have bounds : -2 ^ 63 ≤ op.contract.apply (-2 ^ 31) (-1) ∧
      op.contract.apply (-2 ^ 31) (-1) < 2 ^ 63 := by
    rw [value]; omega
  have large : ¬ IntSmall (op.contract.apply (-2 ^ 31) (-1)) := by
    rw [value]; unfold IntSmall; omega
  have parameters : (op.function (objectPointer headerIds) ids d big).parameters =
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)] := rfl
  have byValue : ∀ parameter ∈ (op.function (objectPointer headerIds) ids d big).parameters,
      ClightSemantics.ByValueType parameter.2 := fun _ member => by
    simp only [parameters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact .pointer _ _
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime (op.function (objectPointer headerIds) ids d big)
      [.long (taggedWord (intPayload (-2 ^ 31))), .long (taggedWord (intPayload (-1)))] memory
      (by simpa [Division.function] using names_nodup) byValue (by rw [parameters]; rfl)
  -- The fast path up to `return lean_int64_to_int(e)` (`IntArith.reach_intDivision`).
  obtain ⟨var', statement, pending, temps', reached, stop, frame, run⟩ :=
    (IntArith.reach_intDivision op names_nodup isScalarTarget readerTarget unboxCall isScalar
      firstSmall secondSmall temps).steps entry
      (.ofFunctionEntry entry byValue ⟨fun _ => rfl, fun _ => rfl, trivial⟩
        member_of_declaredParameterValue?)
  obtain ⟨rfl, ⟨zero, -, -⟩ | ⟨-, e, rfl, read, typed⟩⟩ := stop
  · exact absurd zero (by decide)
  -- `lean_int64_to_int` of the word of `2 ^ 31` calls `lean_big_int64_to_int`.
  obtain ⟨result, callMemory, callPreservation, back, fresh, int64ToIntRun⟩ :=
    int64ToInt_big_callReturn bigInt64ToIntTarget contracts framed bounds large reached
      fun later preserved => admitted later (frame.preserves.trans preserved)
  obtain ⟨block, rfl, above, below, count, writable⟩ := fresh large
  have callFrame := frame.preserved callPreservation
  obtain ⟨finalMemory, freeLocals⟩ := callFrame.allocated.freeLocalsExists
    (Memory.functionEntry_localBlocksInjective program runtime entry)
  have notFreed : ∀ range ∈ (clightModel program runtime).blocksOfLocals locals,
      block ≠ range.1 := by
    intro range member same
    obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
    have valid := frame.allocated.blockValid lookup
    rw [← same] at valid
    unfold Memory.State.validBlock at valid
    omega
  have reading : ghost.intOf finalMemory (.pointer block Offset.zero) =
      some (op.contract.apply (-2 ^ 31) (-1)) := by
    have agrees := framed.agrees
      (callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals)
    simp only [MpzGhost.intOf, ite_true] at back ⊢
    rw [agrees]
    exact back
  refine ⟨_, finalMemory,
    callFrame.preserves.freeList (Memory.functionEntry_blocksOfLocalsFresh program runtime entry)
      freeLocals, reading, fun _ =>
    ⟨block, rfl, Nat.le_trans frame.preserves.frontierMonotone above, ?_, ?_, ?_⟩, ?_⟩
  · rw [Memory.State.nextBlock_freeList freeLocals]
    exact below
  · unfold DecRef.CountAt at count ⊢
    rw [← (callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals).load]
    exact count
  · rw [← (callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals).validAccess .int32 0
      .writable]
    exact writable
  -- `return lean_int64_to_int(e)`, from the state that `reach_intDivision` reaches.
  have int64ToIntSteps := fun caller temporary callerLocals callerTemps continuation =>
    (int64ToIntRun caller temporary callerLocals callerTemps continuation).choose_spec
  let int64ToIntFunction :=
    (Laws.globalEnvironment program runtime reached).resolveFunctionMember
      int64ToIntTarget.namesNodup int64ToIntTarget.member locals
      (entry.localAbsent int64ToIntTarget.absent)
  have int64ToIntEval : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals temps reached
        (.variable ids.int64ToInt (IntArithClight.int64ToIntType (objectPointer headerIds)))
        int64ToIntFunction.value :=
    int64ToIntFunction.evaluation
  have int64ToIntFundef : fundefType (.internal (clight1Int64ToIntFunction
      (objectPointer headerIds) ids)) =
        .function [ScalarClight.signedLongType] (objectPointer headerIds)
          Clight.defaultCallingConvention := rfl
  have classifyInt64ToInt : (clightModel program runtime).classifyFunction
      (IntArithClight.int64ToIntType (objectPointer headerIds)) =
        some ([ScalarClight.signedLongType], objectPointer headerIds,
          Clight.defaultCallingConvention) := rfl
  have argument : EvalExprList (clightModel program runtime) locals temps' reached [e]
      [ScalarClight.signedLongType]
      [.long (Contract.IntArith.int64Word (op.contract.apply (-2 ^ 31) (-1)))] :=
    evalArgs?_sound (frame.evalVar temps')
      (by simp only [evalArgs?, read reached, typed] <;> rfl)
  have returnCast : (clightModel program runtime).cast (.pointer block Offset.zero)
      (objectPointer headerIds) (op.function (objectPointer headerIds) ids d big).returnType
      callMemory = some (.pointer block Offset.zero) := rfl
  intro caller target callerLocals callerTemps continuation
  obtain ⟨_, prefixSteps⟩ := run (.call (some target) caller callerLocals callerTemps continuation)
  apply Exists.intro
  apply Steps.internal_function _ _ _ _ _ _ _ _ _ entry
  apply prefixSteps.trans
  simp only [IntArithClight.returnCall, pendingContinuation]
  clight_steps [classifyInt64ToInt, int64ToIntEval, int64ToIntFunction.findFunction,
    int64ToIntFundef, argument, int64ToIntSteps, returnCast, freeLocals]

/-- **The four division functions on every pair of `Int`s where the slow path builds its result,
but the quotients of `-2 ^ 31` by `-1`, with no target for `lean_big_int64_to_int`.** Under the
premises of `division_small_callReturn` and `division_heap_callReturn`, the call of the Clight1
function of `op` from `memory` on every `x` and `y` that the ghost reads as `a` and `b` in every
memory that preserves the blocks of `memory`, where it also admits the contracts, on which the
slow path builds its result (`built`) and that are not a quotient of `-2 ^ 31` by `-1`
(`noOverflow`), returns a value that the ghost reads in the final memory as
`op.contract.apply a b` (`CallReturnsInt`): two tagged words then have a small result
(`IntArith.apply_small_or_overflow`), every other pair is a `HeapPair`. `DivisionTargets.callReturn`
drops `noOverflow`. -/
theorem division_callReturn (op : Division) {ids : Identifiers} {d : DivisionIdentifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (names_nodup : (ids.first :: ids.second :: (op.variables d).map Prod.fst).Nodup)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (readerTarget : CallTarget program (op.function (objectPointer headerIds) ids d big)
      (op.reader ids d)
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary op.readType))
    (unboxCall : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary op.readType) scalarUnbox (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program (op.function (objectPointer headerIds) ids d big)
      ids.int64ToInt (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (zeroBoxTarget : op.quotient = true →
      CallTarget program (op.function (objectPointer headerIds) ids d big) ids.box
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (bigTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big) big
      (Contract.IntArith.family.entry (.big op.contract)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Int}
    (built : op.contract.effect x y = .built)
    (noOverflow : ¬(op.quotient = true ∧ a = -2 ^ 31 ∧ b = -1)) (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧ ghost.intOf later x = some a ∧
        ghost.intOf later y = some b) :
    CallReturnsInt program runtime ghost (op.function (objectPointer headerIds) ids d big) [x, y]
      memory (op.contract.apply a b) := by
  obtain ⟨-, readX, readY⟩ := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  rcases tagged_or_heapPair readX readY with ⟨fa, fb, rfl, rfl⟩ | heap
  · exact division_small_callReturn op boxIds names_nodup isScalarTarget readerTarget
      unboxCall int64ToIntTarget boxTarget zeroBoxTarget boxPointer isScalar ghost fa fb
      ((IntArith.apply_small_or_overflow op fa fb).resolve_right noOverflow) memory
  · exact division_heap_callReturn op names_nodup isScalarTarget bigTarget isScalar contracts
      framed heap built memory reads

/-- **The call targets of the four division functions.** For `op` in `program` at `runtime`:
`lean_is_scalar` at `ids.isScalar` is the adapted external (`isScalarTarget`); the reader of `op` at
`op.reader ids d` is the Clight1 `clight1ScalarToIntFunction` of `op.readType` (`readerTarget`),
which calls `lean_unbox` at `scalarUnbox`, the inline header's body or the external of its
contract (`unboxCall`, `Unbox.UnboxCall`); `lean_int64_to_int`
at `ids.int64ToInt` is the Clight1 `clight1Int64ToIntFunction` (`int64ToIntTarget`), which calls
the LP64 `lean_box` of `boxIds` at `ids.box` (`boxTarget`) and the external of the contract of
`lean_big_int64_to_int` at `ids.bigInt64ToInt` (`bigInt64ToIntTarget`); the function of a quotient
calls that `lean_box` at `ids.box` (`zeroBoxTarget`); the `lean_object *` of LP64 is that of the
inline header (`boxPointer`); and `big` is the external of the contract of the slow path
`big op.contract` (`bigTarget`). These are the targets of `division_small_callReturn`,
`division_overflow_callReturn` and `division_heap_callReturn`. -/
structure DivisionTargets (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (op : Division) (ids : Identifiers)
    (d : DivisionIdentifiers) (headerIds : InlineHeaderClight.Identifiers)
    (big scalarUnbox scalarArgument scalarTemporary : Clight.Ident)
    (boxIds : InitializationHeaderClight.Identifiers) : Prop where
  isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big)
    ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
    Clight.defaultCallingConvention
  readerTarget : CallTarget program (op.function (objectPointer headerIds) ids d big)
    (op.reader ids d)
    (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
      scalarArgument scalarTemporary op.readType)
  unboxCall : Unbox.UnboxCall program runtime
    (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
      scalarArgument scalarTemporary op.readType) scalarUnbox (objectPointer headerIds)
  int64ToIntTarget : CallTarget program (op.function (objectPointer headerIds) ids d big)
    ids.int64ToInt (clight1Int64ToIntFunction (objectPointer headerIds) ids)
  boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
    ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds)
  zeroBoxTarget : op.quotient = true →
    CallTarget program (op.function (objectPointer headerIds) ids d big) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds)
  boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
    objectPointer headerIds
  bigInt64ToIntTarget : ExternalTarget program
    (clight1Int64ToIntFunction (objectPointer headerIds) ids) ids.bigInt64ToInt
    (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
    (objectPointer headerIds) Clight.defaultCallingConvention
  bigTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big) big
    (Contract.IntArith.family.entry (.big op.contract)).external
    [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
    Clight.defaultCallingConvention

/-- **The four division functions on every pair of `Int`s where the slow path builds its result,
under the contracts.** In every program with the call targets of `DivisionTargets` (`targets`),
at every runtime that includes the adapted `lean_is_scalar` and the contracts of
`Contract.IntArith.family` at a ghost `ghost` with the frame law, the Clight1 function of `op`
with duplicate-free parameter and local variable names, called from `memory` on every `x` and `y`
that the ghost reads as `a` and `b` in every memory that preserves the blocks of `memory`, where it
also admits the contracts, and on which the slow path builds its result (`built`), returns a value
that the ghost reads in the final memory as `op.contract.apply a b` (`CallReturnsInt`). Two tagged
words take the fast path: with a small result it returns the scalar object
(`division_small_callReturn`), and the quotients of `-2 ^ 31` by `-1`, the only other case
(`IntArith.apply_small_or_overflow`), call `lean_big_int64_to_int`
(`division_overflow_callReturn`); every other pair is a `HeapPair` and calls the slow path
(`division_heap_callReturn`). -/
theorem DivisionTargets.callReturn {op : Division} {ids : Identifiers} {d : DivisionIdentifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    {boxIds : InitializationHeaderClight.Identifiers}
    (targets : DivisionTargets program runtime op ids d headerIds big scalarUnbox scalarArgument
      scalarTemporary boxIds)
    (names_nodup : (ids.first :: ids.second :: (op.variables d).map Prod.fst).Nodup)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Int}
    (built : op.contract.effect x y = .built) (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧ ghost.intOf later x = some a ∧
        ghost.intOf later y = some b) :
    CallReturnsInt program runtime ghost (op.function (objectPointer headerIds) ids d big) [x, y]
      memory (op.contract.apply a b) := by
  obtain ⟨-, readX, readY⟩ := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  rcases tagged_or_heapPair readX readY with ⟨fa, fb, rfl, rfl⟩ | heap
  · rcases IntArith.apply_small_or_overflow op fa fb with resultSmall | ⟨quotient, rfl, rfl⟩
    · exact division_small_callReturn op boxIds names_nodup targets.isScalarTarget
        targets.readerTarget targets.unboxCall targets.int64ToIntTarget targets.boxTarget
        targets.zeroBoxTarget targets.boxPointer isScalar ghost fa fb resultSmall memory
    · exact division_overflow_callReturn op quotient names_nodup targets.isScalarTarget
        targets.readerTarget targets.unboxCall targets.int64ToIntTarget
        targets.bigInt64ToIntTarget isScalar contracts framed memory
        fun later preserved => (reads later preserved).1
  · exact division_heap_callReturn op names_nodup targets.isScalarTarget targets.bigTarget isScalar
      contracts framed heap built memory reads

end CertiLean.Tactic.Header.IntArithBig
