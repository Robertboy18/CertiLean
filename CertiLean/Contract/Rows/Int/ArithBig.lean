/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.IntArith
public import CertiLean.Contract.Rows.Int.Arith
public import CertiLean.Contract.Rows.Nat.ArithBig

/-!
# `lean_int_neg`, `lean_int_add`, `lean_int_sub` and `lean_int_mul` under the contracts

The Clight1 bodies of `lean_int_neg` and of the binary `Int` arithmetic of `lean.h`
(`IntArithClight.Operation`, `IntArithClight.clight1IntBinaryFunction`) return the operation's
`Int` in the reading of the ghost of the contracts of `Contract.IntArith` (`MpzGhost.intOf`), for
each operation of the table at once:

* `contractOp`: the operation of `Contract.IntArith` of each operation of the table, with its
  definition (`contractOp_apply`) and its built result (`contractOp_effect`).
* `CallReturnsInt`: the call of a function returns, from one memory, a value that the ghost reads
  in the final memory as a given `Int`, and a result that is not small (`IntSmall`) points to a
  fresh block that holds the count 1; the `Int` form of `NatArithBig.CallReturnsNat`.
* `heap_familyCallReturnInt`: every body of the shape of the Clight run
  `NatArithBig.heap_callReturn`, which the `Int` arithmetic shares with the `Nat` arithmetic, whose
  slow path is a member of any contract family on `Int` with the outcomes of `Contract.IntArith`,
  on a heap argument (`NatArithBig.HeapPair`) where the call builds its result, returns the
  integer of the member's domain.
* `heap_callReturnInt`: its instance at the runtime function `big op` of
  `Contract.IntArith.family` (`Contract.IntArith.effect`), which returns `op.apply a b`.
* `intBinary_heap_callReturn`: its instance at the body of each operation, which calls the slow
  path `lean_int_big_add`, `lean_int_big_sub` or `lean_int_big_mul` under its contract.
* `intBinary_small_callReturn`: on two small arguments with a small result the fast path returns
  the scalar object (`IntArith.computes_intBinary_small_of_unboxCall`), with no contract.
* `toInt_int64Word`, `minimum_signedLessEqual_int64Word` and
  `int64Word_signedLessEqual_maximum`: the signed reading of the `int64_t` word
  (`Contract.IntArith.int64Word`) of an `Int` of the `int64_t` range, and its comparisons with
  `LEAN_MIN_SMALL_INT` and `LEAN_MAX_SMALL_INT`.
* `int64ToInt_big_callReturn`: `lean_int64_to_int` on the word of an `Int` of the `int64_t` range
  that is not small calls `lean_big_int64_to_int` under its contract.
* `intBinary_overflow_callReturn`: on two small arguments whose result is not small the fast path
  computes the `int64_t` word of the result and returns through `int64ToInt_big_callReturn`.
* `tagged_or_heapPair`: two values that the ghost reads as `Int`s are two scalar objects or a
  heap pair.
* `intBinary_callReturn`: every pair of arguments that the ghost reads as `Int`s takes one of the
  three paths, so the function of each operation returns `operation.apply a b`.
* `intNeg_heap_callReturn`, `intNeg_small_callReturn`, `intNeg_overflow_callReturn` and
  `intNeg_callReturn`: the same three paths and their union for `lean_int_neg`
  (`IntArithClight.clight1IntNegFunction`), whose slow path `lean_int_big_neg` is the runtime
  function `neg` of `Contract.IntArith.family`; the one small argument with a large negation is
  `-2 ^ 31`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntArithBig

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.IntArithClight
  (Identifiers Operation clight1IntBinaryFunction clight1IntNegFunction)
open CertiLean.Source.Model (IntSmall intPayload)
open CertiLean.Tactic.Header.NatArithBig (HeapPair heap_callReturn)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The operation of `Contract.IntArith` of an operation of the fast path: `add`, `sub` or
`mul`. -/
def contractOp : Operation → Contract.IntArith
  | .add => .add
  | .sub => .sub
  | .mul => .mul

/-- The contract operation of an operation has its definition. -/
theorem contractOp_apply (operation : Operation) (a b : Int) :
    (contractOp operation).apply a b = operation.apply a b := by
  cases operation <;> rfl

/-- The runtime call of the contract operation of an operation builds its result: only the
remainders retain an argument. -/
theorem contractOp_effect (operation : Operation) (x y : Value) :
    (contractOp operation).effect x y = .built := by
  cases operation <;> rfl

/-- A value that the ghost reads as an `Int` is canonical for the object pointer type. -/
theorem castedValue_of_intOf {ghost : MpzGhost} {memory : Memory.State} {v : Value} {i : Int}
    (headerIds : InlineHeaderClight.Identifiers) (read : ghost.intOf memory v = some i) :
    ClightSemantics.CastedValue (clightModel program runtime) (objectPointer headerIds) v := by
  cases v <;> first | (intro; rfl) | simp [MpzGhost.intOf] at read

/-- The call of the internal function `function` on `arguments` from `memory` returns a value
that the ghost `ghost` reads as `i`: from every caller frame it runs back to the caller, which
executes `skip` with `result` in the temporary, in a final memory `finalMemory` that preserves the
blocks of `memory`; the ghost reads `result` in `finalMemory` as `i`, and when `i` is not small
(`IntSmall`) `result` points to a block at or beyond the frontier of `memory` and below that of
`finalMemory`, whose `m_rc` field is a writable 32-bit location holding the count 1
(`Contract.Allocates`). -/
def CallReturnsInt (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ghost : MpzGhost) (function : Clight.Function) (arguments : List Value)
    (memory : Memory.State) (i : Int) : Prop :=
  ∃ (result : Value) (finalMemory : Memory.State),
    memory.PreservesExistingBlocks finalMemory ∧
    ghost.intOf finalMemory result = some i ∧
    (¬ IntSmall i → ∃ block : Block, result = .pointer block Offset.zero ∧
      memory.nextBlock.toNat ≤ block.toNat ∧ block.toNat < finalMemory.nextBlock.toNat ∧
      DecRef.CountAt finalMemory block Offset.zero 1 ∧
      finalMemory.validAccess .int32 block 0 .writable = true) ∧
    ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment (clightModel program runtime))
      (callerTemps : TempEnvironment (clightModel program runtime))
      (continuation : Continuation (clightModel program runtime)),
      ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) arguments
          (.call (some target) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set target result) finalMemory)

/-- **A body of the shape of `lean_nat_add` on a heap argument, under the contract of a member of
any family on `Int`.** Let `function` have the shape of `NatArithBig.heap_callReturn`, with any
statement `small` on two scalars, and let its `big` be the external of the contract of the member
`s` of a family `family` on `Int` whose outcomes are those of `Contract.IntArith`
(`returns_eq`, `ExternalTarget`). At every runtime that includes the adapted `lean_is_scalar` and
the contracts of `family` at a ghost `ghost` with the frame law, the call of `function` from
`memory` on canonical object pointers `x` and `y` where `x` is a pointer, or `x` a tagged word and
`y` a pointer (`HeapPair`), on which the member builds its result, and where every memory that
preserves the blocks of `memory` is one at which the ghost admits the contracts of `family` and
the domain of `s` holds on `[x, y]` at `i`, returns a value that the ghost reads in the final
memory as `i` (`CallReturnsInt`). -/
theorem heap_familyCallReturnInt {function : Clight.Function}
    {headerIds : InlineHeaderClight.Identifiers}
    {isScalarId big first second firstScalar secondScalar scalars callTemporary : Clight.Ident}
    {small : Clight.Statement}
    (parameters : function.parameters =
      [(first, objectPointer headerIds), (second, objectPointer headerIds)])
    (returnType : function.returnType = objectPointer headerIds)
    (body : function.body =
      .sequence
        (Clight.Statement.makeSeq [
          NatCompareClight.isScalarCall (objectPointer headerIds) isScalarId firstScalar
            (.variable first (objectPointer headerIds)),
          .ifThenElse (.tempVariable firstScalar ScalarClight.uint8Type)
            (Clight.Statement.makeSeq [
              NatCompareClight.isScalarCall (objectPointer headerIds) isScalarId secondScalar
                (.variable second (objectPointer headerIds)),
              .setTemp scalars
                (.cast (.tempVariable secondScalar ScalarClight.uint8Type)
                  ScalarClight.boolType)])
            (.setTemp scalars ScalarClight.zero)])
        (.ifThenElse (.tempVariable scalars ScalarClight.signedIntType) small
          (IntArithClight.returnCall (objectPointer headerIds) callTemporary
            (.variable big
              (NatCompareClight.binaryType (objectPointer headerIds) (objectPointer headerIds)))
            [.variable first (objectPointer headerIds),
              .variable second (objectPointer headerIds)])))
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (isScalarTarget : ExternalTarget program function isScalarId AdaptedHeader.isScalar
      [objectPointer headerIds] AdaptedHeader.uint8Type Clight.defaultCallingConvention)
    {S : Type} {family : Contract.Family S Int}
    (returns_eq : family.Returns = Contract.IntArith.Returns) {s : S}
    (bigTarget : ExternalTarget program function big (family.entry s).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} (heap : HeapPair x y)
    (castX : ClightSemantics.CastedValue (clightModel program runtime) (objectPointer headerIds) x)
    (castY : ClightSemantics.CastedValue (clightModel program runtime) (objectPointer headerIds) y)
    (built : family.effect s [x, y] = .built) {i : Int} (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      family.Admits ghost later ∧ family.Domain s ghost later [x, y] i) :
    CallReturnsInt program runtime ghost function [x, y] memory i := by
  obtain ⟨bodyMemory, result, callMemory, finalMemory, bodyPreservation, returned,
      finalPreservation, frontier, agreesAt, run⟩ :=
    heap_callReturn parameters returnType body namesNodup isScalarTarget bigTarget
      isScalar heap castX castY memory (Contract.IntArith.Returns ghost · .built i · ·)
      fun later preserved => by
        obtain ⟨admits, domain⟩ := reads later preserved
        obtain ⟨value, laterMemory, call, outcome⟩ :=
          family.call_returns contracts admits domain (by rw [built]; trivial)
        rw [built, returns_eq] at outcome
        exact ⟨value, laterMemory, call,
          outcome.elim (fun small => small.2.2 ▸ .refl _)
            fun large => large.2.2.1.preservesExistingBlocks,
          outcome.elim (fun small => by rw [small.2.1]; rfl) fun large => by rw [large.2.1]; rfl,
          outcome⟩
  refine ⟨result, finalMemory, finalPreservation, ?_, fun large => ?_, run⟩
  · rcases returned with ⟨small, rfl, -⟩ | ⟨large, rfl, -, fresh, -⟩
    · exact Contract.IntArith.intOf_tagged ghost finalMemory small
    · simp only [MpzGhost.intOf, ite_true]
      rw [framed.agrees agreesAt, fresh]
      simp only [large, ite_false]
  · rcases returned with ⟨small, -, -⟩ | ⟨-, rfl, allocation, -, -, count, writable⟩
    · exact absurd small large
    · refine ⟨bodyMemory.nextBlock, rfl, bodyPreservation.frontierMonotone,
        frontier ▸ allocation.freshBlockValid, ?_, ?_⟩
      · unfold DecRef.CountAt at count ⊢
        rw [← agreesAt.load]
        exact count
      · rw [← agreesAt.validAccess .int32 0 .writable]
        exact writable

/-- **A body of the shape of `lean_nat_add` on a heap argument, under the contract of the slow
path of an `Int` operation.** Let `function` have the shape of `NatArithBig.heap_callReturn`, with
any statement `small` on two scalars, and let its `big` be the external of the contract of the
runtime function `big op` of `Contract.IntArith.family` (`ExternalTarget`). At every runtime
that includes the adapted `lean_is_scalar` and the contracts of the family at a ghost `ghost`
with the frame law, the call of `function` from `memory` on `x` and `y` where `x` is a pointer,
or `x` a tagged word and `y` a pointer (`HeapPair`), on which the runtime function builds its
result (`Contract.IntArith.effect`), and where every memory that preserves the blocks of `memory`
is one at which the ghost admits the contracts and reads `x` as `a` and `y` as `b`, returns a
value that the ghost reads in the final memory as `op.apply a b` (`CallReturnsInt`). -/
theorem heap_callReturnInt (op : Contract.IntArith) {function : Clight.Function}
    {headerIds : InlineHeaderClight.Identifiers}
    {isScalarId big first second firstScalar secondScalar scalars callTemporary : Clight.Ident}
    {small : Clight.Statement}
    (parameters : function.parameters =
      [(first, objectPointer headerIds), (second, objectPointer headerIds)])
    (returnType : function.returnType = objectPointer headerIds)
    (body : function.body =
      .sequence
        (Clight.Statement.makeSeq [
          NatCompareClight.isScalarCall (objectPointer headerIds) isScalarId firstScalar
            (.variable first (objectPointer headerIds)),
          .ifThenElse (.tempVariable firstScalar ScalarClight.uint8Type)
            (Clight.Statement.makeSeq [
              NatCompareClight.isScalarCall (objectPointer headerIds) isScalarId secondScalar
                (.variable second (objectPointer headerIds)),
              .setTemp scalars
                (.cast (.tempVariable secondScalar ScalarClight.uint8Type)
                  ScalarClight.boolType)])
            (.setTemp scalars ScalarClight.zero)])
        (.ifThenElse (.tempVariable scalars ScalarClight.signedIntType) small
          (IntArithClight.returnCall (objectPointer headerIds) callTemporary
            (.variable big
              (NatCompareClight.binaryType (objectPointer headerIds) (objectPointer headerIds)))
            [.variable first (objectPointer headerIds),
              .variable second (objectPointer headerIds)])))
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (isScalarTarget : ExternalTarget program function isScalarId AdaptedHeader.isScalar
      [objectPointer headerIds] AdaptedHeader.uint8Type Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program function big
      (Contract.IntArith.family.entry (.big op)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} (heap : HeapPair x y) (built : op.effect x y = .built)
    {a b : Int} (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧ ghost.intOf later x = some a ∧
        ghost.intOf later y = some b) :
    CallReturnsInt program runtime ghost function [x, y] memory (op.apply a b) := by
  obtain ⟨-, firstValue, secondValue⟩ := reads memory (.refl _)
  exact heap_familyCallReturnInt parameters returnType body namesNodup isScalarTarget rfl bigTarget
    isScalar contracts framed heap (castedValue_of_intOf headerIds firstValue)
    (castedValue_of_intOf headerIds secondValue) built memory fun later preserved => by
      obtain ⟨admits, laterFirst, laterSecond⟩ := reads later preserved
      exact ⟨admits, x, y, a, b, rfl, heap.not_tagged, laterFirst, laterSecond, rfl⟩

/-- **`lean_int_add`, `lean_int_sub` and `lean_int_mul` on a heap argument, under the contract of
the slow path.** For each `operation`, in every program whose `lean_is_scalar` at `ids.isScalar`
is the adapted external and whose `big` is the external of the contract of the runtime function
`big (contractOp operation)` of `Contract.IntArith.family` (`ExternalTarget`s), at every runtime
that includes the adapted `lean_is_scalar` and the contracts of the family at a ghost `ghost`
with the frame law, the Clight1 function of `operation` with distinct parameters `a1` and `a2`,
called from `memory` on `x` and `y` where `x` is a pointer, or `x` a tagged word and `y` a pointer
(`HeapPair`), and where every memory that preserves the blocks of `memory` is one at which the
ghost admits the contracts and reads `x` as `a` and `y` as `b`, returns a value that the ghost
reads in the final memory as `operation.apply a b` (`CallReturnsInt`). -/
theorem intBinary_heap_callReturn (operation : Operation) {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers} {big : Clight.Ident}
    (first_ne_second : ids.first ≠ ids.second)
    (isScalarTarget : ExternalTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) big
      (Contract.IntArith.family.entry (.big (contractOp operation))).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} (heap : HeapPair x y) {a b : Int}
    (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧ ghost.intOf later x = some a ∧
        ghost.intOf later y = some b) :
    CallReturnsInt program runtime ghost
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) [x, y] memory
      (operation.apply a b) :=
  contractOp_apply operation a b ▸ heap_callReturnInt (contractOp operation)
    (function := clight1IntBinaryFunction operation (objectPointer headerIds) ids big) rfl rfl rfl
    (by simp [clight1IntBinaryFunction, first_ne_second]) isScalarTarget bigTarget isScalar
    contracts framed heap (contractOp_effect operation x y) memory reads

/-- **`lean_int_add`, `lean_int_sub` and `lean_int_mul` on two small `Int`s with a small
result.** Under the premises of `IntArith.computes_intBinary_small_of_unboxCall`, at either
header's `lean_unbox` (`Unbox.UnboxCall`), the call from every memory returns the scalar object of
`operation.apply a b` in a memory that preserves the blocks, which every ghost reads as that `Int`
(`CallReturnsInt`); no contract is called. -/
theorem intBinary_small_callReturn (operation : Operation) {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (first_ne_second : ids.first ≠ ids.second)
    (firstLong_ne_secondLong : ids.firstLongTemporary ≠ ids.secondLongTemporary)
    (isScalarTarget : ExternalTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToInt64Target : CallTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.scalarToInt64
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType))
    (unbox : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType) scalarUnbox
      (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.int64ToInt
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) (ghost : MpzGhost) {a b : Int}
    (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (resultSmall : IntSmall (operation.apply a b)) (memory : Memory.State) :
    CallReturnsInt program runtime ghost
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))] memory
      (operation.apply a b) := by
  obtain ⟨finalMemory, preservation, run⟩ :=
    (IntArith.computes_intBinary_small_of_unboxCall operation boxIds first_ne_second
      firstLong_ne_secondLong isScalarTarget scalarToInt64Target unbox int64ToIntTarget boxTarget
      boxPointer isScalar firstSmall secondSmall resultSmall).callReturn memory
  exact ⟨_, finalMemory, preservation,
    Contract.IntArith.intOf_tagged ghost finalMemory resultSmall,
    fun large => absurd resultSmall large, run⟩


/-! ## `lean_int64_to_int` on a large word -/

/-- The signed value of the `int64_t` word of an `Int` of the `int64_t` range is that `Int`. -/
theorem toInt_int64Word {v : Int} (range : -2 ^ 63 ≤ v ∧ v < 2 ^ 63) :
    (Contract.IntArith.int64Word v).toBitVec.toInt = v := by
  rw [Contract.IntArith.int64Word, IntArith.toBitVec_ofNat_emod, BitVec.toInt_ofInt]
  simp only [Int.bmod]
  split <;> omega

/-- `LEAN_MIN_SMALL_INT <= n` of `lean_int64_to_int` at the word of an `Int` of the `int64_t`
range decides `-2 ^ 31 ≤ v`. -/
theorem minimum_signedLessEqual_int64Word {v : Int} (range : -2 ^ 63 ≤ v ∧ v < 2 ^ 63) :
    FixedWord.signedLessEqual (Word32.toLong .signed (UInt32.ofNat 2147483648))
      (Contract.IntArith.int64Word v) = decide (-2 ^ 31 ≤ v) := by
  unfold FixedWord.signedLessEqual FixedWidth.signedLessEqual
  dsimp only [FixedWord.toBits]
  have minimum : (Word32.toLong .signed (UInt32.ofNat 2147483648)).toBitVec.toInt = -2 ^ 31 := by
    decide
  rw [BitVec.sle_eq_decide, toInt_int64Word range, minimum]

/-- `n <= LEAN_MAX_SMALL_INT` of `lean_int64_to_int` at the word of an `Int` of the `int64_t`
range decides `v ≤ 2 ^ 31 - 1`. -/
theorem int64Word_signedLessEqual_maximum {v : Int} (range : -2 ^ 63 ≤ v ∧ v < 2 ^ 63) :
    FixedWord.signedLessEqual (Contract.IntArith.int64Word v)
      (Word32.toLong .signed (UInt32.ofNat 2147483647)) = decide (v ≤ 2 ^ 31 - 1) := by
  unfold FixedWord.signedLessEqual FixedWidth.signedLessEqual
  dsimp only [FixedWord.toBits]
  have maximum : (Word32.toLong .signed (UInt32.ofNat 2147483647)).toBitVec.toInt = 2 ^ 31 - 1 := by
    decide
  rw [BitVec.sle_eq_decide, toInt_int64Word range, maximum]

/-- **`lean_int64_to_int` on a large word, under the contract of `lean_big_int64_to_int`.** In
every program whose `lean_big_int64_to_int` at `ids.bigInt64ToInt` is the external of the
contract of `Contract.IntArith.family` (`ExternalTarget`), at every runtime that includes the
contracts of the family at a ghost with the frame law, the Clight1 `lean_int64_to_int`
(`IntArithClight.clight1Int64ToIntFunction`) over the `lean_object *` of `headerIds`, called from
`memory` on the `int64_t` word of every `v` of the `int64_t` range that is not small
(`IntSmall`), where the ghost admits the contracts in every memory that preserves the blocks of
`memory`, returns a value that the ghost reads in the final memory as `v` (`CallReturnsInt`):
one of the tests `LEAN_MIN_SMALL_INT <= n` and `n <= LEAN_MAX_SMALL_INT` fails, so the `&&` is
`0` and the function calls `lean_big_int64_to_int`. -/
theorem int64ToInt_big_callReturn {headerIds : InlineHeaderClight.Identifiers} {ids : Identifiers}
    (bigTarget : ExternalTarget program
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids) ids.bigInt64ToInt
      (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
      (objectPointer headerIds) Clight.defaultCallingConvention)
    {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) {v : Int} (range : -2 ^ 63 ≤ v ∧ v < 2 ^ 63) (large : ¬ IntSmall v)
    (memory : Memory.State)
    (admitted : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later) :
    CallReturnsInt program runtime ghost
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids)
      [.long (Contract.IntArith.int64Word v)] memory v := by
  have parameters :
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids).parameters =
        [(ids.value, ScalarClight.signedLongType)] := rfl
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids)
      [.long (Contract.IntArith.int64Word v)] memory
      (by simp [IntArithClight.clight1Int64ToIntFunction])
      (fun _ member => by
        simp only [parameters, List.mem_cons, List.not_mem_nil, or_false] at member
        subst member
        exact .long _ _)
      (by rw [parameters]; rfl)
  have bodyPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  obtain ⟨result, callMemory, external, returns⟩ :=
    Contract.IntArith.family.call_returns contracts (admitted bodyMemory bodyPreservation)
      (s := .int64ToInt) (arguments := [.long (Contract.IntArith.int64Word v)])
      ⟨v, rfl, range, large, rfl⟩ trivial
  have outcome : Contract.IntArith.Returns ghost bodyMemory .built v result callMemory := returns
  have back := Contract.IntArith.intOf_of_returns outcome
  obtain ⟨rfl, allocation, -, -, count, writable⟩ :
      Contract.Allocates ghost bodyMemory v result callMemory := by
    rcases outcome with ⟨small, -, -⟩ | ⟨-, allocates⟩
    · exact absurd small large
    · exact allocates
  generalize word : Contract.IntArith.int64Word v = w at external
  have low := minimum_signedLessEqual_int64Word range
  have high := int64Word_signedLessEqual_maximum range
  rw [word] at low high
  have castW : ∀ m : Memory.State, (clightModel program runtime).cast (.long w)
      ScalarClight.signedLongType ScalarClight.signedLongType m = some (.long w) :=
    fun _ => rfl
  obtain ⟨valueRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (identifier := ids.value) (type := ScalarClight.signedLongType) (value := .long w)
    (by rw [parameters, ← word]; exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.long _ _) castW)
  let bigFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      bigTarget.namesNodup bigTarget.member locals (entry.localAbsent bigTarget.absent)
  have invariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  obtain ⟨finalMemory, freeLocals⟩ :=
    Memory.LocalAllocationInvariant.freeLocalsExists (runtime := runtime)
      (invariant.ofPreservesExistingBlocks allocation.preservesExistingBlocks)
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have notFreed : ∀ range ∈ (clightModel program runtime).blocksOfLocals locals,
      bodyMemory.nextBlock ≠ range.1 := by
    intro range member same
    obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
    exact bodyMemory.validBlock_ne_nextBlock _ (invariant.blockValid lookup) same.symm
  have finalPreservation : memory.PreservesExistingBlocks finalMemory :=
    (bodyPreservation.trans allocation.preservesExistingBlocks).freeList
      (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) freeLocals
  have reading : ghost.intOf finalMemory (.pointer bodyMemory.nextBlock Offset.zero) = some v := by
    have agrees := framed.agrees
      (callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals)
    simp only [MpzGhost.intOf, ite_true] at back ⊢
    rw [agrees]
    exact back
  have agreesAt := callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals
  refine ⟨_, finalMemory, finalPreservation, reading, fun _ =>
    ⟨bodyMemory.nextBlock, rfl, bodyPreservation.frontierMonotone, ?_, ?_, ?_⟩, ?_⟩
  · rw [Memory.State.nextBlock_freeList freeLocals]
    exact allocation.freshBlockValid
  · unfold DecRef.CountAt at count ⊢
    rw [← agreesAt.load]
    exact count
  · rw [← agreesAt.validAccess .int32 0 .writable]
    exact writable
  have wordSize : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals temps bodyMemory NatCompareClight.wordSizeTest
        (.int (UInt32.ofNat 1)) :=
    fun _ => evalExpr?_sound (var := fun _ _ => none) (fun _ _ _ none => nomatch none) rfl
  have wordSizeTrue : (clightModel program runtime).boolValue (.int (UInt32.ofNat 1))
      ScalarClight.signedIntType bodyMemory = some true := rfl
  have minimum : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals temps bodyMemory
        (.cast IntArithClight.intMinimum ScalarClight.signedIntType)
        (.int (UInt32.ofNat 2147483648)) :=
    fun _ => evalExpr?_sound (var := fun _ _ => none) (fun _ _ _ none => nomatch none) rfl
  have maximum : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals temps bodyMemory
        (.cast NatToIntClight.intMaximum ScalarClight.signedIntType)
        (.int (UInt32.ofNat 2147483647)) :=
    fun _ => evalExpr?_sound (var := fun _ _ => none) (fun _ _ _ none => nomatch none) rfl
  have lowTest : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals
        (temps.set ids.minimumTemporary (.int (UInt32.ofNat 2147483648))) bodyMemory
        (.binary .lessEqual (.tempVariable ids.minimumTemporary ScalarClight.signedIntType)
          (.variable ids.value ScalarClight.signedLongType) ScalarClight.signedIntType)
        (Scalar.valueOfBool (decide (-2 ^ 31 ≤ v))) := fun _ => by
    rw [← low]
    exact .binary CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self valueRead.evaluation rfl
  have highTest : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals
        (temps.set ids.maximumTemporary (.int (UInt32.ofNat 2147483647))) bodyMemory
        (.cast (.binary .lessEqual (.variable ids.value ScalarClight.signedLongType)
          (.tempVariable ids.maximumTemporary ScalarClight.signedIntType)
          ScalarClight.signedIntType) ScalarClight.boolType)
        (Scalar.valueOfBool (decide (v ≤ 2 ^ 31 - 1))) := fun _ => by
    have compare : (clightModel program runtime).binary .lessEqual (.long w)
        ScalarClight.signedLongType (.int (UInt32.ofNat 2147483647)) ScalarClight.signedIntType
        bodyMemory = some (Scalar.valueOfBool (FixedWord.signedLessEqual w
          (Word32.toLong .signed (UInt32.ofNat 2147483647)))) := rfl
    have castBool : ∀ b : Bool, (clightModel program runtime).cast (Scalar.valueOfBool b)
        ScalarClight.signedIntType ScalarClight.boolType bodyMemory =
          some (Scalar.valueOfBool b) := fun b => by cases b <;> rfl
    rw [← high]
    exact .cast (.binary valueRead.evaluation
      CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self compare) (castBool _)
  have classifyBig : (clightModel program runtime).classifyFunction
      (IntArithClight.int64ToIntType (objectPointer headerIds)) =
        some ([ScalarClight.signedLongType], objectPointer headerIds,
          Clight.defaultCallingConvention) := rfl
  have argument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals temps bodyMemory
        [.variable ids.value ScalarClight.signedLongType] [ScalarClight.signedLongType]
        [.long w] :=
    fun _ => .cons valueRead.evaluation (castW bodyMemory) .nil
  have bigSteps : ∀ (caller : Clight.Function) (temporary : Clight.Ident)
      (locals : LocalEnvironment (clightModel program runtime))
      (temps : TempEnvironment (clightModel program runtime))
      (continuation : Continuation (clightModel program runtime)),
      Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.external (Contract.IntArith.family.entry .int64ToInt).external
            [ScalarClight.signedLongType] (objectPointer headerIds)
            Clight.defaultCallingConvention) [.long w]
          (.call (some temporary) caller locals temps continuation) bodyMemory)
        [runtime.emptyTrace, (clightModel program runtime).emptyTrace]
        (.executing caller .skip continuation locals (temps.set temporary _)
          callMemory) :=
    fun _ _ _ _ _ => .cons (.externalFunction external) (.cons .returnState (.refl _))
  have returnCast : (clightModel program runtime).cast (.pointer bodyMemory.nextBlock Offset.zero)
      (objectPointer headerIds)
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids).returnType
      callMemory = some (.pointer bodyMemory.nextBlock Offset.zero) := rfl
  have zeroFalse : (clightModel program runtime).boolValue (.int Word32.zero)
      ScalarClight.signedIntType bodyMemory = some false := rfl
  have body : (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids).body =
      IntArithClight.int64ToIntStatement (objectPointer headerIds) ids
        (.variable ids.value ScalarClight.signedLongType) := rfl
  simp only [IntArithClight.int64ToIntStatement, IntArithClight.boundStatement,
    IntArithClight.returnCall] at body
  rw [← word]
  by_cases above : -2 ^ 31 ≤ v
  · have below : ¬ v ≤ 2 ^ 31 - 1 := fun below => large ⟨above, by omega⟩
    simp only [above, below, decide_true, decide_false] at lowTest highTest
    have oneTrue : (clightModel program runtime).boolValue (.int Word32.one)
        ScalarClight.signedIntType bodyMemory = some true := rfl
    intro caller target callerLocals callerTemps continuation
    apply Exists.intro
    clight_steps [entry, body, wordSize, wordSizeTrue, minimum, lowTest, oneTrue, maximum,
      highTest, zeroFalse, classifyBig, bigFunction.evaluation, bigFunction.findFunction,
      argument, bigSteps, returnCast, freeLocals]
  · simp only [above, decide_false] at lowTest
    intro caller target callerLocals callerTemps continuation
    apply Exists.intro
    clight_steps [entry, body, wordSize, wordSizeTrue, minimum, lowTest, zeroFalse, classifyBig,
      bigFunction.evaluation, bigFunction.findFunction, argument, bigSteps, returnCast,
      freeLocals]

/-- **The binary `Int` arithmetic on two small `Int`s whose result is not small, under the contract
of `lean_big_int64_to_int`.** Under the premises of `IntArith.computes_intBinary_small_of_unboxCall`
without `lean_box`, with the external of the contract of `lean_big_int64_to_int` at
`ids.bigInt64ToInt` (`int64ToInt_big_callReturn`), at a runtime that includes the contracts of
`Contract.IntArith.family` at a ghost with the frame law, the call of the Clight1 function of
`operation` from `memory` on the scalar objects of small `a` and `b` whose result
`operation.apply a b` is not small, where the ghost admits the contracts in every memory that
preserves the blocks of `memory`, returns a value that the ghost reads in the final memory as
`operation.apply a b` (`CallReturnsInt`): both arguments are scalars, `lean_scalar_to_int64` reads
them, and `lean_int64_to_int` of the `int64_t` result, which is the word of `operation.apply a b`
(`IntArith.word_ofNat_emod`, `Contract.IntArith.apply_bounds`), calls `lean_big_int64_to_int`. -/
theorem intBinary_overflow_callReturn (operation : Operation) {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (first_ne_second : ids.first ≠ ids.second)
    (firstLong_ne_secondLong : ids.firstLongTemporary ≠ ids.secondLongTemporary)
    (isScalarTarget : ExternalTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToInt64Target : CallTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.scalarToInt64
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType))
    (unbox : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType) scalarUnbox
      (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.int64ToInt
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (bigInt64ToIntTarget : ExternalTarget program
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids) ids.bigInt64ToInt
      (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
      (objectPointer headerIds) Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (resultLarge : ¬ IntSmall (operation.apply a b)) (memory : Memory.State)
    (admitted : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later) :
    CallReturnsInt program runtime ghost
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))] memory
      (operation.apply a b) := by
  have parameters :
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big).parameters =
        [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)] := rfl
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))] memory
      (by simpa [clight1IntBinaryFunction] using first_ne_second)
      (fun _ member => by
        simp only [parameters, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> exact .pointer _ _)
      (by rw [parameters]; rfl)
  have bodyPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  have castX := castedValue_of_intOf (program := program) (runtime := runtime) headerIds
    (Contract.IntArith.intOf_tagged ghost bodyMemory firstSmall)
  have castY := castedValue_of_intOf (program := program) (runtime := runtime) headerIds
    (Contract.IntArith.intOf_tagged ghost bodyMemory secondSmall)
  obtain ⟨firstRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (identifier := ids.first) (type := objectPointer headerIds)
    (value := .long (taggedWord (intPayload a)))
    (by rw [parameters]; exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) castX)
  obtain ⟨secondRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (identifier := ids.second) (type := objectPointer headerIds)
    (value := .long (taggedWord (intPayload b)))
    (by rw [parameters]; exact .tail _ _ _ (.head _ _))
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) castY)
  obtain ⟨firstMemory, firstPreservation, firstCall⟩ :=
    (IntArith.computes_scalarToInt64_of_unboxCall unbox
      (taggedWord (intPayload a))).callReturn bodyMemory
  obtain ⟨secondMemory, secondPreservation, secondCall⟩ :=
    (IntArith.computes_scalarToInt64_of_unboxCall unbox
      (taggedWord (intPayload b))).callReturn firstMemory
  rw [Contract.OfNat.scalarToInt64_taggedWord firstSmall] at firstCall
  rw [Contract.OfNat.scalarToInt64_taggedWord secondSmall] at secondCall
  have secondAgain := Laws.LocalRead.afterEntryPreservation entry secondRead firstPreservation
  have toSecond := bodyPreservation.trans (firstPreservation.trans secondPreservation)
  have bounds := Contract.IntArith.apply_bounds (contractOp operation) firstSmall secondSmall
  rw [contractOp_apply] at bounds
  obtain ⟨result, callMemory, callPreservation, back, fresh, int64ToIntRun⟩ :=
    int64ToInt_big_callReturn bigInt64ToIntTarget contracts framed bounds resultLarge
      secondMemory fun later preserved => admitted later (toSecond.trans preserved)
  obtain ⟨block, rfl, above, below, count, writable⟩ := fresh resultLarge
  obtain ⟨finalMemory, freeLocals, finalPreservation⟩ :=
    Memory.functionEntry_freeLocalsAfterPreservation program runtime entry
      (firstPreservation.trans (secondPreservation.trans callPreservation))
  have invariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  have notFreed : ∀ range ∈ (clightModel program runtime).blocksOfLocals locals,
      block ≠ range.1 := by
    intro range member same
    obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
    have valid := invariant.blockValid lookup
    rw [← same] at valid
    unfold Memory.State.validBlock at valid
    have := (firstPreservation.trans secondPreservation).frontierMonotone
    omega
  have reading : ghost.intOf finalMemory (.pointer block Offset.zero) =
      some (operation.apply a b) := by
    have agrees := framed.agrees
      (callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals)
    simp only [MpzGhost.intOf, ite_true] at back ⊢
    rw [agrees]
    exact back
  have agreesAt := callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals
  refine ⟨_, finalMemory, finalPreservation, reading, fun _ =>
    ⟨block, rfl, Nat.le_trans toSecond.frontierMonotone above, ?_, ?_, ?_⟩, ?_⟩
  · rw [Memory.State.nextBlock_freeList freeLocals]
    exact below
  · unfold DecRef.CountAt at count ⊢
    rw [← agreesAt.load]
    exact count
  · rw [← agreesAt.validAccess .int32 0 .writable]
    exact writable
  have firstSteps := fun caller temporary callerLocals callerTemps continuation =>
    (firstCall caller temporary callerLocals callerTemps continuation).choose_spec
  have secondSteps := fun caller temporary callerLocals callerTemps continuation =>
    (secondCall caller temporary callerLocals callerTemps continuation).choose_spec
  have int64ToIntSteps := fun caller temporary callerLocals callerTemps continuation =>
    (int64ToIntRun caller temporary callerLocals callerTemps continuation).choose_spec
  let isScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      isScalarTarget.namesNodup isScalarTarget.member locals
      (entry.localAbsent isScalarTarget.absent)
  let firstScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      scalarToInt64Target.namesNodup scalarToInt64Target.member locals
      (entry.localAbsent scalarToInt64Target.absent)
  let secondScalarFunction :=
    (Laws.globalEnvironment program runtime firstMemory).resolveFunctionMember
      scalarToInt64Target.namesNodup scalarToInt64Target.member locals
      (entry.localAbsent scalarToInt64Target.absent)
  let int64ToIntFunction :=
    (Laws.globalEnvironment program runtime secondMemory).resolveFunctionMember
      int64ToIntTarget.namesNodup int64ToIntTarget.member locals
      (entry.localAbsent int64ToIntTarget.absent)
  have firstScalarEval : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals temps bodyMemory
        (.variable ids.scalarToInt64 (IntArithClight.scalarToInt64Type (objectPointer headerIds)))
        firstScalarFunction.value :=
    firstScalarFunction.evaluation
  have secondScalarEval : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals temps firstMemory
        (.variable ids.scalarToInt64 (IntArithClight.scalarToInt64Type (objectPointer headerIds)))
        secondScalarFunction.value :=
    secondScalarFunction.evaluation
  have int64ToIntEval : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals temps secondMemory
        (.variable ids.int64ToInt (IntArithClight.int64ToIntType (objectPointer headerIds)))
        int64ToIntFunction.value :=
    int64ToIntFunction.evaluation
  have scalarFundef : fundefType (.internal (NatCompareClight.clight1ScalarToIntFunction
      (objectPointer headerIds) scalarUnbox scalarArgument scalarTemporary
      ScalarClight.signedLongType)) =
        .function [objectPointer headerIds] ScalarClight.signedLongType
          Clight.defaultCallingConvention := rfl
  have int64ToIntFundef : fundefType (.internal (IntArithClight.clight1Int64ToIntFunction
      (objectPointer headerIds) ids)) =
        .function [ScalarClight.signedLongType] (objectPointer headerIds)
          Clight.defaultCallingConvention := rfl
  have classifyIsScalar : (clightModel program runtime).classifyFunction
      (NatCompareClight.isScalarType (objectPointer headerIds)) =
        some ([objectPointer headerIds], ScalarClight.uint8Type,
          Clight.defaultCallingConvention) := rfl
  have classifyScalar : (clightModel program runtime).classifyFunction
      (IntArithClight.scalarToInt64Type (objectPointer headerIds)) =
        some ([objectPointer headerIds], ScalarClight.signedLongType,
          Clight.defaultCallingConvention) := rfl
  have classifyInt64ToInt : (clightModel program runtime).classifyFunction
      (IntArithClight.int64ToIntType (objectPointer headerIds)) =
        some ([ScalarClight.signedLongType], objectPointer headerIds,
          Clight.defaultCallingConvention) := rfl
  have firstArgument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals temps bodyMemory
        [.variable ids.first (objectPointer headerIds)] [objectPointer headerIds]
        [.long (taggedWord (intPayload a))] :=
    fun _ => .cons firstRead.evaluation (castX bodyMemory) .nil
  have secondArgument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals temps bodyMemory
        [.variable ids.second (objectPointer headerIds)] [objectPointer headerIds]
        [.long (taggedWord (intPayload b))] :=
    fun _ => .cons secondRead.evaluation (castY bodyMemory) .nil
  have secondAgainArgument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals temps firstMemory
        [.variable ids.second (objectPointer headerIds)] [objectPointer headerIds]
        [.long (taggedWord (intPayload b))] :=
    fun _ => .cons secondAgain.evaluation (castY firstMemory) .nil
  have operate : (clightModel program runtime).binary operation.binary
      (.long (UInt64.ofNat (a % 2 ^ 64).toNat)) ScalarClight.signedLongType
      (.long (UInt64.ofNat (b % 2 ^ 64).toNat)) ScalarClight.signedLongType secondMemory =
        some (.long (Contract.IntArith.int64Word (operation.apply a b))) := by
    rw [Contract.IntArith.int64Word, ← IntArith.word_ofNat_emod]
    cases operation <;> rfl
  have resultArgument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals
        ((temps.set ids.firstLongTemporary (.long (UInt64.ofNat (a % 2 ^ 64).toNat))).set
          ids.secondLongTemporary (.long (UInt64.ofNat (b % 2 ^ 64).toNat))) secondMemory
        [.binary operation.binary
          (.tempVariable ids.firstLongTemporary ScalarClight.signedLongType)
          (.tempVariable ids.secondLongTemporary ScalarClight.signedLongType)
          ScalarClight.signedLongType] [ScalarClight.signedLongType]
        [.long (Contract.IntArith.int64Word (operation.apply a b))] :=
    fun _ => .cons (.binary (.temp (by
      simp only [TempEnvironment.set, firstLong_ne_secondLong, ↓reduceIte]))
      CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self operate) rfl .nil
  have bothEval : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals
        (temps.set ids.secondScalarTemporary (.int (UInt32.ofNat 1))) bodyMemory
        (.cast (.tempVariable ids.secondScalarTemporary ScalarClight.uint8Type)
          ScalarClight.boolType)
        (.int (UInt32.ofNat 1)) :=
    fun _ => .cast CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self rfl
  have answerTrue : (clightModel program runtime).boolValue (.int (UInt32.ofNat 1))
      ScalarClight.uint8Type bodyMemory = some true := rfl
  have bothTrue : (clightModel program runtime).boolValue (.int (UInt32.ofNat 1))
      ScalarClight.signedIntType bodyMemory = some true := rfl
  have returnCast : (clightModel program runtime).cast (.pointer block Offset.zero)
      (objectPointer headerIds)
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big).returnType
      callMemory = some (.pointer block Offset.zero) := rfl
  have firstScalarSteps := fun (caller : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := Clight1FunctionEntry program runtime)
    (objectPointerType := objectPointer headerIds) (memory := bodyMemory)
    (isScalar.call (.tagged (memory := bodyMemory)
      (IsScalarRuntimeLayer.taggedWord_odd (intPayload a))))
    caller ids.firstScalarTemporary
  have secondScalarSteps := fun (caller : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := Clight1FunctionEntry program runtime)
    (objectPointerType := objectPointer headerIds) (memory := bodyMemory)
    (isScalar.call (.tagged (memory := bodyMemory)
      (IsScalarRuntimeLayer.taggedWord_odd (intPayload b))))
    caller ids.secondScalarTemporary
  have body : (clight1IntBinaryFunction operation (objectPointer headerIds) ids big).body =
      IntArithClight.binaryStatement operation (objectPointer headerIds) ids big
        (.variable ids.first (objectPointer headerIds))
        (.variable ids.second (objectPointer headerIds)) := rfl
  simp only [IntArithClight.binaryStatement, IntArithClight.scalarToInt64Call,
    IntArithClight.int64ToIntCall, IntArithClight.returnCall] at body
  intro caller target callerLocals callerTemps continuation
  apply Exists.intro
  clight_steps [entry, body, classifyIsScalar, isScalarFunction.evaluation,
    isScalarFunction.findFunction, firstArgument, firstScalarSteps, answerTrue, secondArgument,
    secondScalarSteps, bothEval, bothTrue, classifyScalar, firstScalarEval,
    firstScalarFunction.findFunction, scalarFundef, firstSteps, secondScalarEval,
    secondScalarFunction.findFunction, secondAgainArgument, secondSteps, classifyInt64ToInt,
    int64ToIntEval, int64ToIntFunction.findFunction, int64ToIntFundef, resultArgument,
    int64ToIntSteps, returnCast, freeLocals]

/-- Two values that the ghost reads as `Int`s are the scalar objects of two small `Int`s, or a
heap pair (`NatArithBig.HeapPair`): the first a pointer, or the first a tagged word and the second
a pointer. -/
theorem tagged_or_heapPair {ghost : MpzGhost} {memory : Memory.State} {x y : Value} {a b : Int}
    (readX : ghost.intOf memory x = some a) (readY : ghost.intOf memory y = some b) :
    (IntSmall a ∧ IntSmall b ∧ x = .long (taggedWord (intPayload a)) ∧
      y = .long (taggedWord (intPayload b))) ∨ HeapPair x y := by
  rcases Contract.NatComparison.read_shape (c := .intEq) readX with ⟨wx, rfl, oddX⟩ |
    ⟨blockX, rfl⟩
  · rcases Contract.NatComparison.read_shape (c := .intEq) readY with ⟨wy, rfl, oddY⟩ |
      ⟨blockY, rfl⟩
    · obtain ⟨fa, rfl⟩ := Contract.IntArith.tagged_of_intOf oddX readX
      obtain ⟨fb, rfl⟩ := Contract.IntArith.tagged_of_intOf oddY readY
      exact .inl ⟨fa, fb, rfl, rfl⟩
    · exact .inr (.inr ⟨wx, rfl, oddX, blockY, Offset.zero, rfl, rfl⟩)
  · exact .inr (.inl ⟨blockX, Offset.zero, rfl, rfl⟩)

/-- **`lean_int_add`, `lean_int_sub` and `lean_int_mul` on every pair of `Int`s, under the
contracts.** Under the premises of `intBinary_small_callReturn`, `intBinary_overflow_callReturn`
and `intBinary_heap_callReturn`, the call of the Clight1 function of `operation` from `memory` on
every `x` and `y` that the ghost reads as `a` and `b` in every memory that preserves the blocks of
`memory`, where it also admits the contracts, returns a value that the ghost reads in the final
memory as `operation.apply a b` (`CallReturnsInt`). Two tagged words whose result is small take
the fast path; two tagged words with a larger result call `lean_big_int64_to_int` through
`lean_int64_to_int`; every other pair is a `HeapPair` and calls the slow path of `operation`. -/
theorem intBinary_callReturn (operation : Operation) {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (first_ne_second : ids.first ≠ ids.second)
    (firstLong_ne_secondLong : ids.firstLongTemporary ≠ ids.secondLongTemporary)
    (isScalarTarget : ExternalTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToInt64Target : CallTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.scalarToInt64
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType))
    (unbox : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType) scalarUnbox
      (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) ids.int64ToInt
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (bigInt64ToIntTarget : ExternalTarget program
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids) ids.bigInt64ToInt
      (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
      (objectPointer headerIds) Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) big
      (Contract.IntArith.family.entry (.big (contractOp operation))).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Int} (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧ ghost.intOf later x = some a ∧
        ghost.intOf later y = some b) :
    CallReturnsInt program runtime ghost
      (clight1IntBinaryFunction operation (objectPointer headerIds) ids big) [x, y] memory
      (operation.apply a b) := by
  obtain ⟨-, readX, readY⟩ := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  rcases tagged_or_heapPair readX readY with ⟨fa, fb, rfl, rfl⟩ | heap
  · by_cases small : IntSmall (operation.apply a b)
    · exact intBinary_small_callReturn operation boxIds first_ne_second
        firstLong_ne_secondLong isScalarTarget scalarToInt64Target unbox int64ToIntTarget
        boxTarget boxPointer isScalar ghost fa fb small memory
    · exact intBinary_overflow_callReturn operation first_ne_second firstLong_ne_secondLong
        isScalarTarget scalarToInt64Target unbox int64ToIntTarget bigInt64ToIntTarget
        isScalar contracts framed fa fb small memory fun later preserved =>
          (reads later preserved).1
  · exact intBinary_heap_callReturn operation first_ne_second isScalarTarget bigTarget isScalar
      contracts framed heap memory reads

/-! ## `lean_int_neg` -/

/-- **`lean_int_neg` on a big integer, under the contract of `lean_int_big_neg`.** In every
program whose `lean_is_scalar` at `ids.isScalar` is the adapted external and whose `big` is the
external of the contract of the runtime function `neg` of `Contract.IntArith.family`
(`ExternalTarget`s), at every runtime that includes the adapted `lean_is_scalar` and the contracts
of the family at a ghost `ghost` with the frame law, the Clight1 `lean_int_neg`, called from
`memory` on a pointer at an even offset that the ghost reads as `a` in every memory that preserves
the blocks of `memory`, where it also admits the contracts, returns a value that the ghost reads
in the final memory as `-a` (`CallReturnsInt`): `lean_is_scalar` fails and the body returns the
result of `lean_int_big_neg`. -/
theorem intNeg_heap_callReturn {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers} {big : Clight.Ident}
    (isScalarTarget : ExternalTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) big
      (Contract.IntArith.family.entry .neg).external [objectPointer headerIds]
      (objectPointer headerIds) Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) {block : Block} {offset : Offset} (even : offset % 2 = 0) {a : Int}
    (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧
        ghost.intOf later (.pointer block offset) = some a) :
    CallReturnsInt program runtime ghost
      (clight1IntNegFunction (objectPointer headerIds) ids big) [.pointer block offset] memory
      (-a) := by
  have parameters : (clight1IntNegFunction (objectPointer headerIds) ids big).parameters =
      [(ids.argument, objectPointer headerIds)] := rfl
  have castX := castedValue_of_intOf (program := program) (runtime := runtime) headerIds
    (reads memory (.refl _)).2
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (clight1IntNegFunction (objectPointer headerIds) ids big) [.pointer block offset] memory
      (by simp [clight1IntNegFunction])
      (fun _ member => by
        simp only [parameters, List.mem_cons, List.not_mem_nil, or_false] at member
        subst member
        exact .pointer _ _)
      (by rw [parameters]; rfl)
  have bodyPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  obtain ⟨admits, laterValue⟩ := reads bodyMemory bodyPreservation
  obtain ⟨result, callMemory, externalCall, returns⟩ :=
    Contract.IntArith.family.call_returns contracts admits
      (s := .neg) (arguments := [.pointer block offset])
      ⟨_, a, rfl, fun tagged => tagged, laterValue, rfl⟩ trivial
  have returned : Contract.IntArith.Returns ghost bodyMemory .built (-a) result callMemory :=
    returns
  have callPreservation : bodyMemory.PreservesExistingBlocks callMemory :=
    returned.elim (fun small => small.2.2 ▸ .refl _) fun large => large.2.2.1.preservesExistingBlocks
  have returnCast : (clightModel program runtime).cast result (objectPointer headerIds)
      (clight1IntNegFunction (objectPointer headerIds) ids big).returnType callMemory =
        some result :=
    returned.elim (fun small => by rw [small.2.1]; rfl) fun large => by rw [large.2.1]; rfl
  obtain ⟨argumentRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (identifier := ids.argument) (type := objectPointer headerIds) (value := .pointer block offset)
    (by rw [parameters]; exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) castX)
  let isScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      isScalarTarget.namesNodup isScalarTarget.member locals
      (entry.localAbsent isScalarTarget.absent)
  let bigFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      bigTarget.namesNodup bigTarget.member locals (entry.localAbsent bigTarget.absent)
  have invariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  obtain ⟨finalMemory, freeLocals⟩ :=
    Memory.LocalAllocationInvariant.freeLocalsExists (runtime := runtime)
      (invariant.ofPreservesExistingBlocks callPreservation)
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have notFreed : ∀ range ∈ (clightModel program runtime).blocksOfLocals locals,
      bodyMemory.nextBlock ≠ range.1 := by
    intro range member same
    obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
    exact bodyMemory.validBlock_ne_nextBlock _ (invariant.blockValid lookup) same.symm
  have finalPreservation : memory.PreservesExistingBlocks finalMemory :=
    (bodyPreservation.trans callPreservation).freeList
      (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) freeLocals
  have argument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals temps bodyMemory
        [.variable ids.argument (objectPointer headerIds)] [objectPointer headerIds]
        [.pointer block offset] :=
    fun _ => .cons argumentRead.evaluation (castX bodyMemory) .nil
  have bigSteps : ∀ (caller : Clight.Function) (temporary : Clight.Ident)
      (locals : LocalEnvironment (clightModel program runtime))
      (temps : TempEnvironment (clightModel program runtime))
      (continuation : Continuation (clightModel program runtime)),
      Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.external (Contract.IntArith.family.entry .neg).external
            [objectPointer headerIds] (objectPointer headerIds) Clight.defaultCallingConvention)
          [.pointer block offset]
          (.call (some temporary) caller locals temps continuation) bodyMemory)
        [runtime.emptyTrace, (clightModel program runtime).emptyTrace]
        (.executing caller .skip continuation locals (temps.set temporary result)
          callMemory) :=
    fun _ _ _ _ _ => .cons (.externalFunction externalCall) (.cons .returnState (.refl _))
  have classifyIsScalar : (clightModel program runtime).classifyFunction
      (NatCompareClight.isScalarType (objectPointer headerIds)) =
        some ([objectPointer headerIds], ScalarClight.uint8Type,
          Clight.defaultCallingConvention) := rfl
  have classifyBig : (clightModel program runtime).classifyFunction
      (IntArithClight.unaryType (objectPointer headerIds)) =
        some ([objectPointer headerIds], objectPointer headerIds,
          Clight.defaultCallingConvention) := rfl
  have answerFalse : (clightModel program runtime).boolValue (.int (UInt32.ofNat 0))
      ScalarClight.uint8Type bodyMemory = some false := rfl
  have scalarSteps := fun (caller : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := Clight1FunctionEntry program runtime)
    (objectPointerType := objectPointer headerIds) (memory := bodyMemory)
    (isScalar.call (.heap (memory := bodyMemory) (block := block) even)) caller
    ids.firstScalarTemporary
  have body : (clight1IntNegFunction (objectPointer headerIds) ids big).body =
      IntArithClight.negStatement (objectPointer headerIds) ids big
        (.variable ids.argument (objectPointer headerIds)) := rfl
  simp only [IntArithClight.negStatement, IntArithClight.scalarToInt64Call,
    IntArithClight.int64ToIntCall, IntArithClight.returnCall] at body
  refine ⟨result, finalMemory, finalPreservation, ?_, fun large => ?_, ?_⟩
  · rcases returned with ⟨small, rfl, -⟩ | ⟨large, rfl, -, fresh, -⟩
    · exact Contract.IntArith.intOf_tagged ghost finalMemory small
    · simp only [MpzGhost.intOf, ite_true]
      rw [framed.agrees (callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals), fresh]
      simp only [large, ite_false]
  · rcases returned with ⟨small, -, -⟩ | ⟨-, rfl, allocation, -, -, count, writable⟩
    · exact absurd small large
    · have agreesAt := callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals
      refine ⟨bodyMemory.nextBlock, rfl, bodyPreservation.frontierMonotone,
        Memory.State.nextBlock_freeList freeLocals ▸ allocation.freshBlockValid, ?_, ?_⟩
      · unfold DecRef.CountAt at count ⊢
        rw [← agreesAt.load]
        exact count
      · rw [← agreesAt.validAccess .int32 0 .writable]
        exact writable
  intro caller target callerLocals callerTemps continuation
  apply Exists.intro
  clight_steps [entry, body, classifyIsScalar, isScalarFunction.evaluation,
    isScalarFunction.findFunction, argument, scalarSteps, answerFalse, classifyBig,
    bigFunction.evaluation, bigFunction.findFunction, bigSteps, returnCast, freeLocals]


/-- **`lean_int_neg` on a small `Int` with a small negation.** Under the premises of
`IntArith.computes_intNeg_small_of_unboxCall`, at either header's `lean_unbox`
(`Unbox.UnboxCall`), the call from every memory returns the scalar object of `-a` in a memory
that preserves the blocks, which every ghost reads as that `Int` (`CallReturnsInt`); no contract
is called. -/
theorem intNeg_small_callReturn {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (isScalarTarget : ExternalTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToInt64Target : CallTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.scalarToInt64
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType))
    (unbox : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType) scalarUnbox
      (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.int64ToInt
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) (ghost : MpzGhost) {a : Int}
    (small : IntSmall a) (negSmall : IntSmall (-a)) (memory : Memory.State) :
    CallReturnsInt program runtime ghost
      (clight1IntNegFunction (objectPointer headerIds) ids big)
      [.long (taggedWord (intPayload a))] memory (-a) := by
  obtain ⟨finalMemory, preservation, run⟩ :=
    (IntArith.computes_intNeg_small_of_unboxCall boxIds isScalarTarget scalarToInt64Target unbox
      int64ToIntTarget boxTarget boxPointer isScalar small negSmall).callReturn memory
  exact ⟨_, finalMemory, preservation, Contract.IntArith.intOf_tagged ghost finalMemory negSmall,
    fun large => absurd negSmall large, run⟩

/-- **`lean_int_neg` on a small `Int` whose negation is not small, under the contract of
`lean_big_int64_to_int`.** Under the premises of `IntArith.computes_intNeg_small_of_unboxCall`
without `lean_box`, with the external of the contract of `lean_big_int64_to_int` at
`ids.bigInt64ToInt` (`int64ToInt_big_callReturn`), at a runtime that includes the contracts of
`Contract.IntArith.family` at a ghost with the frame law, the call of the Clight1 `lean_int_neg`
from `memory` on the scalar object of a small `a` whose negation is not small (`a = -2 ^ 31`),
where the ghost admits the contracts in every memory that preserves the blocks of `memory`,
returns a value that the ghost reads in the final memory as `-a` (`CallReturnsInt`): the argument
is a scalar, `lean_scalar_to_int64` reads it, and `lean_int64_to_int` of the `int64_t` negation,
which is the word of `-a` (`IntArith.neg_ofNat_emod`), calls `lean_big_int64_to_int`. -/
theorem intNeg_overflow_callReturn {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (isScalarTarget : ExternalTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToInt64Target : CallTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.scalarToInt64
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType))
    (unbox : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType) scalarUnbox
      (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.int64ToInt
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (bigInt64ToIntTarget : ExternalTarget program
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids) ids.bigInt64ToInt
      (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
      (objectPointer headerIds) Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) {a : Int} (small : IntSmall a) (negLarge : ¬ IntSmall (-a))
    (memory : Memory.State)
    (admitted : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later) :
    CallReturnsInt program runtime ghost
      (clight1IntNegFunction (objectPointer headerIds) ids big)
      [.long (taggedWord (intPayload a))] memory (-a) := by
  have parameters : (clight1IntNegFunction (objectPointer headerIds) ids big).parameters =
      [(ids.argument, objectPointer headerIds)] := rfl
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (clight1IntNegFunction (objectPointer headerIds) ids big)
      [.long (taggedWord (intPayload a))] memory
      (by simp [clight1IntNegFunction])
      (fun _ member => by
        simp only [parameters, List.mem_cons, List.not_mem_nil, or_false] at member
        subst member
        exact .pointer _ _)
      (by rw [parameters]; rfl)
  have bodyPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  have castX := castedValue_of_intOf (program := program) (runtime := runtime) headerIds
    (Contract.IntArith.intOf_tagged ghost bodyMemory small)
  obtain ⟨argumentRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (identifier := ids.argument) (type := objectPointer headerIds)
    (value := .long (taggedWord (intPayload a)))
    (by rw [parameters]; exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) castX)
  obtain ⟨firstMemory, firstPreservation, firstCall⟩ :=
    (IntArith.computes_scalarToInt64_of_unboxCall unbox
      (taggedWord (intPayload a))).callReturn bodyMemory
  rw [Contract.OfNat.scalarToInt64_taggedWord small] at firstCall
  have toFirst := bodyPreservation.trans firstPreservation
  have bounds : -2 ^ 63 ≤ -a ∧ -a < 2 ^ 63 := by
    unfold IntSmall at small
    omega
  obtain ⟨result, callMemory, callPreservation, back, fresh, int64ToIntRun⟩ :=
    int64ToInt_big_callReturn bigInt64ToIntTarget contracts framed bounds negLarge
      firstMemory fun later preserved => admitted later (toFirst.trans preserved)
  obtain ⟨block, rfl, above, below, count, writable⟩ := fresh negLarge
  obtain ⟨finalMemory, freeLocals, finalPreservation⟩ :=
    Memory.functionEntry_freeLocalsAfterPreservation program runtime entry
      (firstPreservation.trans callPreservation)
  have invariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  have notFreed : ∀ range ∈ (clightModel program runtime).blocksOfLocals locals,
      block ≠ range.1 := by
    intro range member same
    obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
    have valid := invariant.blockValid lookup
    rw [← same] at valid
    unfold Memory.State.validBlock at valid
    have := firstPreservation.frontierMonotone
    omega
  have reading : ghost.intOf finalMemory (.pointer block Offset.zero) = some (-a) := by
    have agrees := framed.agrees
      (callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals)
    simp only [MpzGhost.intOf, ite_true] at back ⊢
    rw [agrees]
    exact back
  have agreesAt := callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals
  refine ⟨_, finalMemory, finalPreservation, reading, fun _ =>
    ⟨block, rfl, Nat.le_trans toFirst.frontierMonotone above, ?_, ?_, ?_⟩, ?_⟩
  · rw [Memory.State.nextBlock_freeList freeLocals]
    exact below
  · unfold DecRef.CountAt at count ⊢
    rw [← agreesAt.load]
    exact count
  · rw [← agreesAt.validAccess .int32 0 .writable]
    exact writable
  have firstSteps := fun caller temporary callerLocals callerTemps continuation =>
    (firstCall caller temporary callerLocals callerTemps continuation).choose_spec
  have int64ToIntSteps := fun caller temporary callerLocals callerTemps continuation =>
    (int64ToIntRun caller temporary callerLocals callerTemps continuation).choose_spec
  let isScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      isScalarTarget.namesNodup isScalarTarget.member locals
      (entry.localAbsent isScalarTarget.absent)
  let scalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      scalarToInt64Target.namesNodup scalarToInt64Target.member locals
      (entry.localAbsent scalarToInt64Target.absent)
  let int64ToIntFunction :=
    (Laws.globalEnvironment program runtime firstMemory).resolveFunctionMember
      int64ToIntTarget.namesNodup int64ToIntTarget.member locals
      (entry.localAbsent int64ToIntTarget.absent)
  have scalarEval : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals temps bodyMemory
        (.variable ids.scalarToInt64 (IntArithClight.scalarToInt64Type (objectPointer headerIds)))
        scalarFunction.value :=
    scalarFunction.evaluation
  have int64ToIntEval : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals temps firstMemory
        (.variable ids.int64ToInt (IntArithClight.int64ToIntType (objectPointer headerIds)))
        int64ToIntFunction.value :=
    int64ToIntFunction.evaluation
  have scalarFundef : fundefType (.internal (NatCompareClight.clight1ScalarToIntFunction
      (objectPointer headerIds) scalarUnbox scalarArgument scalarTemporary
      ScalarClight.signedLongType)) =
        .function [objectPointer headerIds] ScalarClight.signedLongType
          Clight.defaultCallingConvention := rfl
  have int64ToIntFundef : fundefType (.internal (IntArithClight.clight1Int64ToIntFunction
      (objectPointer headerIds) ids)) =
        .function [ScalarClight.signedLongType] (objectPointer headerIds)
          Clight.defaultCallingConvention := rfl
  have classifyIsScalar : (clightModel program runtime).classifyFunction
      (NatCompareClight.isScalarType (objectPointer headerIds)) =
        some ([objectPointer headerIds], ScalarClight.uint8Type,
          Clight.defaultCallingConvention) := rfl
  have classifyScalar : (clightModel program runtime).classifyFunction
      (IntArithClight.scalarToInt64Type (objectPointer headerIds)) =
        some ([objectPointer headerIds], ScalarClight.signedLongType,
          Clight.defaultCallingConvention) := rfl
  have classifyInt64ToInt : (clightModel program runtime).classifyFunction
      (IntArithClight.int64ToIntType (objectPointer headerIds)) =
        some ([ScalarClight.signedLongType], objectPointer headerIds,
          Clight.defaultCallingConvention) := rfl
  have argument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals temps bodyMemory
        [.variable ids.argument (objectPointer headerIds)] [objectPointer headerIds]
        [.long (taggedWord (intPayload a))] :=
    fun _ => .cons argumentRead.evaluation (castX bodyMemory) .nil
  have negate : (clightModel program runtime).unary .neg
      (.long (UInt64.ofNat (a % 2 ^ 64).toNat)) ScalarClight.signedLongType firstMemory =
        some (.long (Contract.IntArith.int64Word (-a))) := by
    rw [Contract.IntArith.int64Word, ← IntArith.neg_ofNat_emod]
    rfl
  have resultArgument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals
        (temps.set ids.firstLongTemporary (.long (UInt64.ofNat (a % 2 ^ 64).toNat))) firstMemory
        [.unary .neg (.tempVariable ids.firstLongTemporary ScalarClight.signedLongType)
          ScalarClight.signedLongType] [ScalarClight.signedLongType]
        [.long (Contract.IntArith.int64Word (-a))] :=
    fun _ => .cons (.unary CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self negate) rfl .nil
  have answerTrue : (clightModel program runtime).boolValue (.int (UInt32.ofNat 1))
      ScalarClight.uint8Type bodyMemory = some true := rfl
  have returnCast : (clightModel program runtime).cast (.pointer block Offset.zero)
      (objectPointer headerIds)
      (clight1IntNegFunction (objectPointer headerIds) ids big).returnType
      callMemory = some (.pointer block Offset.zero) := rfl
  have scalarSteps := fun (caller : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := Clight1FunctionEntry program runtime)
    (objectPointerType := objectPointer headerIds) (memory := bodyMemory)
    (isScalar.call (.tagged (memory := bodyMemory)
      (IsScalarRuntimeLayer.taggedWord_odd (intPayload a))))
    caller ids.firstScalarTemporary
  have body : (clight1IntNegFunction (objectPointer headerIds) ids big).body =
      IntArithClight.negStatement (objectPointer headerIds) ids big
        (.variable ids.argument (objectPointer headerIds)) := rfl
  simp only [IntArithClight.negStatement, IntArithClight.scalarToInt64Call,
    IntArithClight.int64ToIntCall, IntArithClight.returnCall] at body
  intro caller target callerLocals callerTemps continuation
  apply Exists.intro
  clight_steps [entry, body, classifyIsScalar, isScalarFunction.evaluation,
    isScalarFunction.findFunction, argument, scalarSteps, answerTrue, classifyScalar, scalarEval,
    scalarFunction.findFunction, scalarFundef, firstSteps, classifyInt64ToInt, int64ToIntEval,
    int64ToIntFunction.findFunction, int64ToIntFundef, resultArgument, int64ToIntSteps,
    returnCast, freeLocals]

/-- **`lean_int_neg` on every `Int`, under the contracts.** Under the premises of
`intNeg_small_callReturn`, `intNeg_overflow_callReturn` and `intNeg_heap_callReturn`, the call of
the Clight1 `lean_int_neg` from `memory` on every `x` that the ghost reads as `a` in every memory
that preserves the blocks of `memory`, where it also admits the contracts, returns a value that
the ghost reads in the final memory as `-a` (`CallReturnsInt`). A tagged word whose negation is
small takes the fast path; the tagged word of `-2 ^ 31` calls `lean_big_int64_to_int` through
`lean_int64_to_int`; a pointer calls `lean_int_big_neg`. -/
theorem intNeg_callReturn {ids : Identifiers} {headerIds : InlineHeaderClight.Identifiers}
    {big scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (isScalarTarget : ExternalTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToInt64Target : CallTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.scalarToInt64
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType))
    (unbox : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary ScalarClight.signedLongType) scalarUnbox
      (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) ids.int64ToInt
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (bigInt64ToIntTarget : ExternalTarget program
      (IntArithClight.clight1Int64ToIntFunction (objectPointer headerIds) ids) ids.bigInt64ToInt
      (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
      (objectPointer headerIds) Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program
      (clight1IntNegFunction (objectPointer headerIds) ids big) big
      (Contract.IntArith.family.entry .neg).external [objectPointer headerIds]
      (objectPointer headerIds) Clight.defaultCallingConvention)
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x : Value} {a : Int} (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧ ghost.intOf later x = some a) :
    CallReturnsInt program runtime ghost
      (clight1IntNegFunction (objectPointer headerIds) ids big) [x] memory (-a) := by
  obtain ⟨-, readX⟩ := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  rcases Contract.NatComparison.read_shape (c := .intEq) readX with ⟨wx, rfl, oddX⟩ |
    ⟨blockX, rfl⟩
  · obtain ⟨small, rfl⟩ := Contract.IntArith.tagged_of_intOf oddX readX
    by_cases negSmall : IntSmall (-a)
    · exact intNeg_small_callReturn boxIds isScalarTarget scalarToInt64Target unbox
        int64ToIntTarget boxTarget boxPointer isScalar ghost small negSmall memory
    · exact intNeg_overflow_callReturn isScalarTarget scalarToInt64Target unbox int64ToIntTarget
        bigInt64ToIntTarget isScalar contracts framed small negSmall memory
          fun later preserved => (reads later preserved).1
  · exact intNeg_heap_callReturn isScalarTarget bigTarget isScalar contracts framed rfl memory
      reads

end CertiLean.Tactic.Header.IntArithBig
