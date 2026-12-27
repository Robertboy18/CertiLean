/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Nat.Arith
public import CertiLean.Contract.Rows.Nat.ArithFast
public import CertiLean.Runtime.Header.Inline.CallSiteFrom
public import CertiLean.Runtime.Header.Inline.Nat.SubDefinitions
public import CertiLean.Simulation.Concrete.Data.Release

/-!
# The Clight bodies of `lean_nat_add` and `lean_nat_sub` off the fast path, under the contracts

The second branch of `Contract.NatArith.Inline` is the call of the runtime function under its
contract (`NatArith.family`). This module runs the Clight1 bodies whose heap branch is the call
`lean_nat_big_op(a1, a2)` on that branch when an argument is a heap pointer:

* `heap_callRun`: the Clight run of every such body on a heap argument (`HeapPair`), at any
  external `big` that keeps the frontier from going down and the blocks that are fresh since the
  call: it may write old blocks, as the count store of a retained argument does.
* `heap_callReturn`: its case at any
  external `big` that returns from every memory that preserves the blocks with a property
  `outcome`; the run returns the external's result to every caller after freeing the local
  blocks. The slow paths of the `Int` arithmetic share it.
* `family_callReturn`: every Clight1 function whose parameters are `a1` and `a2` and whose body
  has the shape of `lean_nat_add` and `lean_nat_sub` (the two `lean_is_scalar` tests, any
  statement on two scalars, otherwise `return lean_nat_big_op(a1, a2);`), at the contract of a
  member `s` of any `Contract.Family` on `Nat` whose outcomes are `Contract.NatArith.Returns`, at
  every runtime that includes the adapted `lean_is_scalar` and the contracts of the family at a
  ghost `ghost` with the frame law, on `x` and `y` where `x` is a pointer, or `x` is a tagged word
  and `y` a pointer (`HeapPair`), that are a call of the domain of `s` with the number `n` and on
  which `s` builds its result, runs from every memory back to every caller with a value `result`
  that the ghost reads in the final memory as `n`; a large result points to a fresh block.
* `big_callReturn`: its instance at `NatArith.family` and the member `big op`, on `x` and `y`
  read by the ghost as `a` and `b`, with the number `op.apply a b`.
* `natAdd_big_callReturn` and `natSub_big_callReturn`: its instances at the Clight1
  `lean_nat_add` (`NatAddClight.clight1NatAddFunction`, `lean_nat_big_add`) and `lean_nat_sub`
  (`NatSubClight.clight1NatSubFunction`, `lean_nat_big_sub`).
* `tagged_or_heapPair`: two values that the ghost reads as numbers are two tagged words or a
  `HeapPair`.
* `natSub_callReturn`: `lean_nat_sub` on every pair of values that the ghost reads as numbers:
  two tagged words take the fast path (`NatArithFast.computes_natSub_inline_fast`, whose
  difference never overflows), every other pair calls `lean_nat_big_sub`.
* `usizeToNat_big_callReturn`: the Clight1 `lean_usize_to_nat` of LP64 on a word at or above
  `2 ^ 63` calls `lean_big_usize_to_nat` under its contract.
* `natAdd_overflow_callReturn`: `lean_nat_add` on two tagged words whose sum is at or above
  `2 ^ 63`: both unboxes run, and `lean_usize_to_nat` of the sum allocates through
  `usizeToNat_big_callReturn`.
* `natAdd_callReturn`: `lean_nat_add` on every pair of values that the ghost reads as numbers:
  the fast path, the overflow of two tagged words, or the call of `lean_nat_big_add`.

The contract call is made from the memory of the function entry, after the entry has allocated
the blocks of the parameters (and of the local variables of `lean_nat_sub`), so the fresh block of
a large result is the frontier of that memory. The local blocks lie below it, so freeing them
keeps the block, and the frame law keeps its reading in the final memory.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatArithBig

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

/-- `usizeToNat initIds literalIds` is the Clight1 `lean_usize_to_nat` of LP64. -/
local notation "usizeToNat" => Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The arguments on which `lean_nat_add` calls `lean_nat_big_add` and which the adapted
`lean_is_scalar` classifies: `x` a pointer at an even offset, or `x` a tagged word and `y` a
pointer at an even offset. -/
def HeapPair (x y : Value) : Prop :=
  (∃ block offset, x = .pointer block offset ∧ offset % 2 = 0) ∨
    ∃ word, x = .long word ∧ word % 2 = 1 ∧
      ∃ block offset, y = .pointer block offset ∧ offset % 2 = 0

/-- A pair of `HeapPair` is not a pair of tagged words. -/
theorem HeapPair.not_tagged {x y : Value} (heap : HeapPair x y) :
    ¬ (Contract.IsTaggedWord x ∧ Contract.IsTaggedWord y) := by
  rintro ⟨tx, ty⟩
  rcases heap with ⟨_, _, rfl, -⟩ | ⟨_, -, -, _, _, rfl, -⟩
  · exact tx
  · exact ty

/-- A value that a ghost reads as a number is canonical for the object pointer type. -/
theorem castedValue_of_natOf {ghost : MpzGhost} {memory : Memory.State} {v : Value} {n : Nat}
    (headerIds : InlineHeaderClight.Identifiers) (read : ghost.natOf memory v = some n) :
    ClightSemantics.CastedValue (clightModel program runtime) (objectPointer headerIds) v := by
  cases v <;> first | (intro; rfl) | simp [MpzGhost.natOf] at read

/-- The call of the internal function `function` on `arguments` from `memory` returns a value
that the ghost `ghost` reads as `n`: from every caller frame it runs back to the caller, which
executes `skip` with `result` in the temporary, in a final memory `finalMemory` that preserves the
blocks of `memory`; the ghost reads `result` in
`finalMemory` as `n`, and from `2 ^ 63` on `result` points to a block at or beyond the frontier of
`memory` and below that of `finalMemory`, whose `m_rc` field is a writable 32-bit location
holding the count 1 (`Contract.Allocates`). -/
def CallReturnsNat (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ghost : MpzGhost) (function : Clight.Function) (arguments : List Value)
    (memory : Memory.State) (n : Nat) : Prop :=
  ∃ (result : Value) (finalMemory : Memory.State),
    memory.PreservesExistingBlocks finalMemory ∧
    ghost.natOf finalMemory result = some n ∧
    (Source.Model.bound ≤ n → ∃ block : Block, result = .pointer block Offset.zero ∧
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

/-- **A body of the shape of `lean_nat_add` on a heap argument, at a slow path that may write
existing blocks.** As `heap_callReturn`, but the external need only keep the frontier from not
going down and change no block that is valid at the call of the external and not valid in
`memory` (the fresh local blocks of `function` among them); it may write the blocks of `memory`,
as `lean_inc` does on a retained argument. Then the entry of `function` reaches a memory
`bodyMemory` that preserves the blocks of `memory`, from which the external returns `result` in
`callMemory` with `outcome`, and the call of `function` on `x` and `y` from `memory` runs back to
every caller with `result` in a final memory that agrees with `callMemory` on every block valid in
`memory`, has the frontier of `callMemory` and agrees with it at the frontier block of
`bodyMemory`, since the local blocks it frees are fresh. -/
theorem heap_callRun {function : Clight.Function}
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
    {external : Clight.ExternalFunction}
    (bigTarget : ExternalTarget program function big external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {x y : Value} (heap : HeapPair x y)
    (castX : ClightSemantics.CastedValue (clightModel program runtime) (objectPointer headerIds) x)
    (castY : ClightSemantics.CastedValue (clightModel program runtime) (objectPointer headerIds) y)
    (memory : Memory.State) (outcome : Memory.State → Value → Memory.State → Prop)
    (call : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ∃ result callMemory,
        runtime.externalCall external [x, y] later runtime.emptyTrace result callMemory ∧
          later.nextBlock.toNat ≤ callMemory.nextBlock.toNat ∧
          (∀ block, ¬ memory.validBlock block → later.validBlock block →
            later.AgreesAt callMemory block) ∧
          (clightModel program runtime).cast result (objectPointer headerIds)
            (objectPointer headerIds) callMemory = some result ∧
          outcome later result callMemory) :
    ∃ bodyMemory result callMemory finalMemory,
      memory.PreservesExistingBlocks bodyMemory ∧ outcome bodyMemory result callMemory ∧
      (∀ block, memory.validBlock block → callMemory.AgreesAt finalMemory block) ∧
      finalMemory.nextBlock = callMemory.nextBlock ∧
      callMemory.AgreesAt finalMemory bodyMemory.nextBlock ∧
      ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : LocalEnvironment (clightModel program runtime))
        (callerTemps : TempEnvironment (clightModel program runtime))
        (continuation : Continuation (clightModel program runtime)),
        ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal function) [x, y]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target result) finalMemory) := by
  have byValue : ∀ parameter ∈ function.parameters,
      ClightSemantics.ByValueType parameter.2 := fun _ member => by
    simp only [parameters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact .pointer _ _
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      function [x, y] memory namesNodup byValue (by rw [parameters]; rfl)
  have bodyPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  obtain ⟨result, callMemory, externalCall, callFrontier, callAgrees, returnCast, holds⟩ :=
    call bodyMemory bodyPreservation
  obtain ⟨firstRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (identifier := first) (type := objectPointer headerIds) (value := x)
    (by rw [parameters]; exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) castX)
  obtain ⟨secondRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (identifier := second) (type := objectPointer headerIds) (value := y)
    (by rw [parameters]; exact .tail _ _ _ (.head _ _))
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) castY)
  let isScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      isScalarTarget.namesNodup isScalarTarget.member locals
      (entry.localAbsent isScalarTarget.absent)
  let bigFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      bigTarget.namesNodup bigTarget.member locals (entry.localAbsent bigTarget.absent)
  have invariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  have localFresh : ∀ {identifier localBlock type}, locals identifier = some (localBlock, type) →
      ¬ memory.validBlock localBlock := by
    intro identifier localBlock type lookup
    exact Memory.functionEntry_blocksOfLocalsFresh program runtime entry (localBlock, 0, _)
      (List.mem_map.mpr ⟨(identifier, (localBlock, type)),
        (locals.elementsLookup identifier (localBlock, type)).mpr lookup, rfl⟩)
  have injective : locals.BlocksInjective :=
    Memory.functionEntry_localBlocksInjective program runtime entry
  obtain ⟨finalMemory, freeLocals⟩ :=
    Memory.LocalAllocationInvariant.freeLocalsExists (runtime := runtime)
      (invariant.ofAgreesAt_of_le callFrontier fun lookup =>
        callAgrees _ (localFresh lookup) (invariant.blockValid lookup)) injective
  have notFreed : ∀ range ∈ (clightModel program runtime).blocksOfLocals locals,
      bodyMemory.nextBlock ≠ range.1 := by
    intro range member same
    obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
    exact bodyMemory.validBlock_ne_nextBlock _ (invariant.blockValid lookup) same.symm
  have firstArgument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals temps bodyMemory
        [.variable first (objectPointer headerIds)] [objectPointer headerIds] [x] :=
    fun _ => .cons firstRead.evaluation (castX bodyMemory) .nil
  have bothArguments : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals temps bodyMemory
        [.variable first (objectPointer headerIds), .variable second (objectPointer headerIds)]
        [objectPointer headerIds, objectPointer headerIds] [x, y] :=
    fun _ => .cons firstRead.evaluation (castX bodyMemory)
      (.cons secondRead.evaluation (castY bodyMemory) .nil)
  have bigSteps : ∀ (caller : Clight.Function) (temporary : Clight.Ident)
      (locals : LocalEnvironment (clightModel program runtime))
      (temps : TempEnvironment (clightModel program runtime))
      (continuation : Continuation (clightModel program runtime)),
      Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.external external [objectPointer headerIds, objectPointer headerIds]
            (objectPointer headerIds) Clight.defaultCallingConvention) [x, y]
          (.call (some temporary) caller locals temps continuation) bodyMemory)
        [runtime.emptyTrace, (clightModel program runtime).emptyTrace]
        (.executing caller .skip continuation locals (temps.set temporary result)
          callMemory) :=
    fun _ _ _ _ _ => .cons (.externalFunction externalCall) (.cons .returnState (.refl _))
  have zeroEval : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals temps bodyMemory ScalarClight.zero
        ((clightModel program runtime).intValue (UInt32.ofNat 0)) :=
    fun _ => .constInt
  have finalAgrees : ∀ block, memory.validBlock block → callMemory.AgreesAt finalMemory block :=
    fun _ valid => callMemory.freeList_agreesAt_of_blocks_ne
      (fun range member same => Memory.functionEntry_blocksOfLocalsFresh program runtime entry
        range member (same ▸ valid)) freeLocals
  have returnCast' : (clightModel program runtime).cast result (objectPointer headerIds)
      function.returnType callMemory = some result := by
    rw [returnType]
    exact returnCast
  have classifyIsScalar : (clightModel program runtime).classifyFunction
      (NatCompareClight.isScalarType (objectPointer headerIds)) =
        some ([objectPointer headerIds], ScalarClight.uint8Type,
          Clight.defaultCallingConvention) := rfl
  have classifyBig : (clightModel program runtime).classifyFunction
      (NatCompareClight.binaryType (objectPointer headerIds) (objectPointer headerIds)) =
        some ([objectPointer headerIds, objectPointer headerIds], objectPointer headerIds,
          Clight.defaultCallingConvention) := rfl
  have zeroFalse : (clightModel program runtime).boolValue
      ((clightModel program runtime).intValue (UInt32.ofNat 0)) ScalarClight.signedIntType
        bodyMemory = some false := rfl
  have answerFalse : (clightModel program runtime).boolValue (.int (UInt32.ofNat 0))
      ScalarClight.uint8Type bodyMemory = some false := rfl
  have answerTrue : (clightModel program runtime).boolValue (.int (UInt32.ofNat 1))
      ScalarClight.uint8Type bodyMemory = some true := rfl
  refine ⟨bodyMemory, result, callMemory, finalMemory, bodyPreservation, holds,
    finalAgrees, Memory.State.nextBlock_freeList freeLocals,
    callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals, ?_⟩
  rcases heap with ⟨block, offset, rfl, even⟩ | ⟨word, rfl, odd, block, offset, rfl, even⟩
  · have firstSteps := fun (caller : Clight.Function) => AdaptedHeader.isScalar_steps
      (functionEntry := Clight1FunctionEntry program runtime)
      (objectPointerType := objectPointer headerIds) (memory := bodyMemory)
      (isScalar.call (.heap (memory := bodyMemory) (block := block) even)) caller firstScalar
    intro caller target callerLocals callerTemps continuation
    apply Exists.intro
    clight_steps [entry, body, classifyIsScalar, isScalarFunction.evaluation,
      isScalarFunction.findFunction, firstArgument, firstSteps, answerFalse, zeroEval,
      zeroFalse, classifyBig, bigFunction.evaluation, bigFunction.findFunction, bothArguments,
      bigSteps, returnCast', freeLocals]
  · have secondArgument : ∀ temps : TempEnvironment (clightModel program runtime),
        EvalExprList (clightModel program runtime) locals temps bodyMemory
          [.variable second (objectPointer headerIds)] [objectPointer headerIds]
          [.pointer block offset] :=
      fun _ => .cons secondRead.evaluation (castY bodyMemory) .nil
    have bothEval : ∀ temps : TempEnvironment (clightModel program runtime),
        EvalExpr (clightModel program runtime) locals
          (temps.set secondScalar (.int (UInt32.ofNat 0))) bodyMemory
          (.cast (.tempVariable secondScalar ScalarClight.uint8Type) ScalarClight.boolType)
          (.int (UInt32.ofNat 0)) :=
      fun _ => .cast CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self rfl
    have bothFalse : (clightModel program runtime).boolValue (.int (UInt32.ofNat 0))
        ScalarClight.signedIntType bodyMemory = some false := rfl
    have firstSteps := fun (caller : Clight.Function) => AdaptedHeader.isScalar_steps
      (functionEntry := Clight1FunctionEntry program runtime)
      (objectPointerType := objectPointer headerIds) (memory := bodyMemory)
      (isScalar.call (.tagged (memory := bodyMemory) odd)) caller firstScalar
    have secondSteps := fun (caller : Clight.Function) => AdaptedHeader.isScalar_steps
      (functionEntry := Clight1FunctionEntry program runtime)
      (objectPointerType := objectPointer headerIds) (memory := bodyMemory)
      (isScalar.call (.heap (memory := bodyMemory) (block := block) even)) caller secondScalar
    intro caller target callerLocals callerTemps continuation
    apply Exists.intro
    clight_steps [entry, body, classifyIsScalar, isScalarFunction.evaluation,
      isScalarFunction.findFunction, firstArgument, firstSteps, answerTrue, secondArgument,
      secondSteps, bothEval, bothFalse, classifyBig, bigFunction.evaluation,
      bigFunction.findFunction, bothArguments, bigSteps, returnCast', freeLocals]

/-- **A body of the shape of `lean_nat_add` on a heap argument, at its slow-path external.** Let
`function` return a `lean_object *`, have the two parameters `a1` (`first`) and `a2` (`second`)
and duplicate-free parameter and local variable names, and let its body be that of
`lean_nat_add` over the reads of `a1` and `a2` with any statement `small` on two scalars and
otherwise the call of the external `big` (`ExternalTarget`). Let `lean_is_scalar` be the adapted
external and the runtime include it. Let `x` be a pointer, or `x` a tagged word and `y` a
pointer (`HeapPair`), both canonical for the object pointer type, and let the external return,
from every memory that preserves the blocks of `memory`, on `x` and `y`, a value canonical for the
object pointer type in a memory that preserves the blocks, with the property `outcome`. Then the
entry of `function` reaches a memory `bodyMemory` that preserves the blocks of `memory`, from
which the external returns `result` in `callMemory` with `outcome`, and the call of `function` on
`x` and `y` from `memory` runs back to every caller with `result` in a final memory that
preserves the blocks of `memory`, has the frontier of `callMemory` and agrees with it at the
frontier block of `bodyMemory`, since the local blocks it frees lie below that block. It is the
Clight run of the slow paths of the Nat and the `Int` arithmetic. -/
theorem heap_callReturn {function : Clight.Function}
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
    {external : Clight.ExternalFunction}
    (bigTarget : ExternalTarget program function big external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {x y : Value} (heap : HeapPair x y)
    (castX : ClightSemantics.CastedValue (clightModel program runtime) (objectPointer headerIds) x)
    (castY : ClightSemantics.CastedValue (clightModel program runtime) (objectPointer headerIds) y)
    (memory : Memory.State) (outcome : Memory.State → Value → Memory.State → Prop)
    (call : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ∃ result callMemory,
        runtime.externalCall external [x, y] later runtime.emptyTrace result callMemory ∧
          later.PreservesExistingBlocks callMemory ∧
          (clightModel program runtime).cast result (objectPointer headerIds)
            (objectPointer headerIds) callMemory = some result ∧
          outcome later result callMemory) :
    ∃ bodyMemory result callMemory finalMemory,
      memory.PreservesExistingBlocks bodyMemory ∧ outcome bodyMemory result callMemory ∧
      memory.PreservesExistingBlocks finalMemory ∧
      finalMemory.nextBlock = callMemory.nextBlock ∧
      callMemory.AgreesAt finalMemory bodyMemory.nextBlock ∧
      ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : LocalEnvironment (clightModel program runtime))
        (callerTemps : TempEnvironment (clightModel program runtime))
        (continuation : Continuation (clightModel program runtime)),
        ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal function) [x, y]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target result) finalMemory) := by
  obtain ⟨bodyMemory, result, callMemory, finalMemory, bodyPreservation, ⟨callPreservation, holds⟩,
      finalAgrees, frontier, agreesAt, steps⟩ :=
    heap_callRun parameters returnType body namesNodup isScalarTarget bigTarget isScalar heap castX
      castY memory
      (fun later result callMemory =>
        later.PreservesExistingBlocks callMemory ∧ outcome later result callMemory)
      fun later preservation => by
        obtain ⟨result, callMemory, external, callPreservation, cast, holds⟩ :=
          call later preservation
        exact ⟨result, callMemory, external, callPreservation.frontierMonotone,
          fun block _ valid => callPreservation.agrees block valid, cast, callPreservation, holds⟩
  have preservation := bodyPreservation.trans callPreservation
  refine ⟨bodyMemory, result, callMemory, finalMemory, bodyPreservation, holds,
    ⟨?_, fun block valid => (preservation.agrees block valid).trans (finalAgrees block valid)⟩,
    frontier, agreesAt, steps⟩
  rw [frontier]
  exact preservation.frontierMonotone

/-- **A body of the shape of `lean_nat_add` on a heap argument, under the contract of a member of
a family.** Let `function` return a `lean_object *`, have the two parameters `a1` (`first`) and
`a2` (`second`) and duplicate-free parameter and local variable names, and let its body be that
of `lean_nat_add` over the reads of `a1` and `a2` with any statement `small` on two scalars. Let
`lean_is_scalar` be the adapted external and `big` name the external of the contract of the
member `s` of a family `family` of runtime functions on `Nat` whose outcomes are those of
`Contract.NatArith.Returns` (`ExternalTarget`), and the runtime include the adapted
`lean_is_scalar` and the contracts of the family at a ghost `ghost` with the frame law. Let `x` be
a pointer, or `x` a tagged word and `y` a pointer (`HeapPair`), both canonical for the object
pointer type, let the member build its result on them (`Family.effect`), and let every memory
that preserves the blocks of `memory` be one at which `ghost` admits the contracts and `[x, y]` is
a call of the domain of `s` with the number `n`. Then the call of `function` on `x` and `y` from
`memory` returns a value that the ghost reads in the final memory as `n` (`CallReturnsNat`). -/
theorem family_callReturn {function : Clight.Function}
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
    {S : Type} {family : Contract.Family S Nat}
    (returns_eq : family.Returns = Contract.NatArith.Returns) {s : S}
    (bigTarget : ExternalTarget program function big (family.entry s).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf family.entries runtime ghost)
    (framed : ghost.Framed)
    {x y : Value} (heap : HeapPair x y)
    (castX : ClightSemantics.CastedValue (clightModel program runtime) (objectPointer headerIds) x)
    (castY : ClightSemantics.CastedValue (clightModel program runtime) (objectPointer headerIds) y)
    (built : family.effect s [x, y] = .built) {n : Nat} (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      family.Admits ghost later ∧ family.Domain s ghost later [x, y] n) :
    CallReturnsNat program runtime ghost function [x, y] memory n := by
  obtain ⟨bodyMemory, result, callMemory, finalMemory, bodyPreservation, outcome,
      finalPreservation, frontier, agreesAt, steps⟩ :=
    heap_callReturn parameters returnType body namesNodup isScalarTarget bigTarget isScalar heap
      castX castY memory
      (fun later result callMemory =>
        Contract.NatArith.Returns ghost later .built n result callMemory)
      fun later preservation => by
        obtain ⟨admits, domain⟩ := reads later preservation
        obtain ⟨result, callMemory, external, returns⟩ :=
          family.call_returns contracts admits domain (by rw [built]; trivial)
        have outcome : Contract.NatArith.Returns ghost later .built n result callMemory := by
          rw [built, returns_eq] at returns
          exact returns
        refine ⟨result, callMemory, external, ?_, ?_, outcome⟩
        · rcases outcome with ⟨-, -, rfl⟩ | ⟨-, -, allocation, -⟩
          · exact .refl _
          · exact allocation.preservesExistingBlocks
        · rcases outcome with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
  have back := Contract.NatArith.natOf_of_returns outcome
  have reading : ghost.natOf finalMemory result = some n := by
    rcases outcome with ⟨fits, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact MpzGhost.natOf_taggedWord ghost finalMemory fits
    · have agrees := framed.agrees agreesAt
      simp only [MpzGhost.natOf, ite_true] at back ⊢
      rw [agrees]
      exact back
  refine ⟨result, finalMemory, finalPreservation, reading, fun large => ?_, steps⟩
  rcases outcome with ⟨fits, -, -⟩ | ⟨-, rfl, allocation, -, -, count, writable⟩
  · exact absurd large (Nat.not_le.mpr fits)
  · refine ⟨bodyMemory.nextBlock, rfl, bodyPreservation.frontierMonotone, ?_, ?_, ?_⟩
    · rw [frontier]
      exact allocation.freshBlockValid
    · unfold DecRef.CountAt at count ⊢
      rw [← agreesAt.load]
      exact count
    · rw [← agreesAt.validAccess .int32 0 .writable]
      exact writable

/-- **A body of the shape of `lean_nat_add` on a heap argument, under the contract of the runtime
function.** Let `function` return a `lean_object *`, have the two parameters `a1` (`first`) and
`a2` (`second`) and duplicate-free parameter and local variable names, and let its body be that
of `lean_nat_add` over the reads of `a1` and `a2` with any statement `small` on two scalars. Let
`lean_is_scalar` be the adapted external and `big` name the external of the contract of the
runtime function `big op` of `NatArith.family` (`ExternalTarget`), and the runtime include the
adapted `lean_is_scalar` and the contracts of the family at a ghost `ghost` with the frame law.
Let `x` be a pointer, or `x` a tagged word and `y` a pointer (`HeapPair`), let the runtime
function return on the numbers `a` and `b` (`Guard`) with a built result, and let every memory
that preserves the blocks of `memory` be one at which `ghost` admits the contracts and reads `x`
as `a` and `y` as `b`. Then the call of `function` on `x` and `y` from `memory` returns a value
that the ghost reads in the final memory as `op.apply a b` (`CallReturnsNat`): the instance of
`family_callReturn` at `NatArith.family` and `big op`. -/
theorem big_callReturn {function : Clight.Function}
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
    {op : Contract.NatArith}
    (bigTarget : ExternalTarget program function big
      (Contract.NatArith.family.entry (.big op)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed)
    {x y : Value} (heap : HeapPair x y) (built : op.effect x y = .built) {a b : Nat}
    (guard : op.Guard a b) (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    CallReturnsNat program runtime ghost function [x, y] memory (op.apply a b) := by
  obtain ⟨-, readX, readY⟩ := reads memory (.refl _)
  exact family_callReturn parameters returnType body namesNodup isScalarTarget rfl bigTarget
    isScalar contracts framed heap (castedValue_of_natOf headerIds readX)
    (castedValue_of_natOf headerIds readY) built memory fun later preservation => by
      obtain ⟨admits, readX, readY⟩ := reads later preservation
      exact ⟨admits, x, y, a, b, rfl, heap.not_tagged, readX, readY, guard, rfl⟩

/-- **`lean_nat_add` on a heap argument, under the contract of `lean_nat_big_add`.** The
instance of `big_callReturn` at the Clight1 `lean_nat_add` with distinct parameters `a1` and `a2`
and the runtime function `big .add`: the ghost reads the result in the final memory as
`a + b`. -/
theorem natAdd_big_callReturn {ids : NatAddClight.Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (first_ne_second : ids.first ≠ ids.second)
    (isScalarTarget : ExternalTarget program
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids)
      ids.big (Contract.NatArith.family.entry (.big .add)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} (heap : HeapPair x y) {a b : Nat}
    (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    CallReturnsNat program runtime ghost
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids) [x, y] memory (a + b) :=
  big_callReturn rfl rfl rfl
    (by simpa [NatAddClight.clight1NatAddFunction] using first_ne_second)
    isScalarTarget (op := .add) bigTarget isScalar contracts framed heap rfl trivial memory reads

/-- **`lean_nat_sub` on a heap argument, under the contract of `lean_nat_big_sub`.** The
instance of `big_callReturn` at the Clight1 `lean_nat_sub` with distinct names of the parameters
`a1` and `a2` and the local variables `n1` and `n2`, and the runtime function `big .sub`: the
ghost reads the result in the final memory as `a - b`. -/
theorem natSub_big_callReturn {ids : NatSubClight.Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue].Nodup)
    (isScalarTarget : ExternalTarget program
      (NatSubClight.clight1NatSubFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program
      (NatSubClight.clight1NatSubFunction (objectPointer headerIds) ids)
      ids.big (Contract.NatArith.family.entry (.big .sub)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} (heap : HeapPair x y) {a b : Nat}
    (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    CallReturnsNat program runtime ghost
      (NatSubClight.clight1NatSubFunction (objectPointer headerIds) ids) [x, y] memory (a - b) :=
  big_callReturn rfl rfl rfl
    (by simpa [NatSubClight.clight1NatSubFunction] using distinct)
    isScalarTarget (op := .sub) bigTarget isScalar contracts framed heap rfl trivial memory reads

/-- Two values that the ghost reads as `Nat`s are the scalar objects of two numbers below
`Source.Model.bound`, or a heap pair (`HeapPair`): the first a pointer, or the first a tagged word
and the second a pointer. -/
theorem tagged_or_heapPair {ghost : MpzGhost} {memory : Memory.State} {x y : Value} {a b : Nat}
    (readX : ghost.natOf memory x = some a) (readY : ghost.natOf memory y = some b) :
    (a < Source.Model.bound ∧ b < Source.Model.bound ∧ x = .long (taggedWord a) ∧
      y = .long (taggedWord b)) ∨ HeapPair x y := by
  rcases Contract.NatComparison.natOf_shape readX with ⟨wx, rfl, oddX, -⟩ | ⟨blockX, rfl⟩
  · rcases Contract.NatComparison.natOf_shape readY with ⟨wy, rfl, oddY, -⟩ | ⟨blockY, rfl⟩
    · obtain ⟨fa, rfl⟩ := Contract.NatArith.tagged_of_natOf oddX readX
      obtain ⟨fb, rfl⟩ := Contract.NatArith.tagged_of_natOf oddY readY
      exact .inl ⟨fa, fb, rfl, rfl⟩
    · exact .inr (.inr ⟨wx, rfl, oddX, blockY, Offset.zero, rfl, rfl⟩)
  · exact .inr (.inl ⟨blockX, Offset.zero, rfl, rfl⟩)

/-- **`lean_nat_sub` on every pair of numbers, under the contracts.** Under the premises of
`NatArithFast.computes_natSub_inline_fast` and `natSub_big_callReturn`, on every `x` and `y`
that the ghost reads as `a` and `b` in every memory that preserves the blocks of `memory`, the
call of the Clight1 `lean_nat_sub` returns a value that the ghost reads in the final memory as
`a - b`. Two tagged words take the fast path, whose difference is below `2 ^ 63`; every other
pair is a `HeapPair` and calls `lean_nat_big_sub`. -/
theorem natSub_callReturn {ids : NatSubClight.Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue].Nodup)
    (isScalarTarget : ExternalTarget program
      (NatSubClight.clight1NatSubFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime
      (NatSubClight.clight1NatSubFunction (objectPointer headerIds) ids) ids.unbox
      (objectPointer headerIds))
    (boxTarget : CallTarget program
      (NatSubClight.clight1NatSubFunction (objectPointer headerIds) ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (bigTarget : ExternalTarget program
      (NatSubClight.clight1NatSubFunction (objectPointer headerIds) ids)
      ids.big (Contract.NatArith.family.entry (.big .sub)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Nat} (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    CallReturnsNat program runtime ghost
      (NatSubClight.clight1NatSubFunction (objectPointer headerIds) ids) [x, y] memory (a - b) := by
  obtain ⟨-, readX, readY⟩ := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  have big := fun (heap : HeapPair x y) =>
    natSub_big_callReturn distinct isScalarTarget bigTarget isScalar contracts framed heap memory
      reads
  rcases tagged_or_heapPair readX readY with ⟨fa, fb, rfl, rfl⟩ | heap
  · have small : a - b < Source.Model.bound := Nat.lt_of_le_of_lt (Nat.sub_le a b) fa
    have fast : Contract.NatArith.sub.fastPath (taggedWord a) (taggedWord b) =
        some (taggedWord (a - b)) := by
      rw [Contract.NatArith.fastPath_tagged .sub fa fb,
        ite_eq_left (show Contract.NatArith.sub.apply a b < Source.Model.bound from small)]
      rfl
    obtain ⟨finalMemory, preservation, run⟩ :=
      (NatArithFast.computes_natSub_inline_fast boxIds distinct isScalarTarget unboxCall
        boxTarget boxPointer isScalar (memory := memory) (finalMemory := memory)
        ⟨_, _, _, rfl, rfl, MpzGhost.taggedWord_odd fa, MpzGhost.taggedWord_odd fb, fast, rfl,
          rfl⟩).callReturn memory
    exact ⟨_, finalMemory, preservation, MpzGhost.natOf_taggedWord _ _ small,
      fun large => absurd small (Nat.not_lt.mpr large), run⟩
  · exact big heap

/-- **`lean_usize_to_nat` on a large word, under the contract of `lean_big_usize_to_nat`.** In
every program whose `lean_big_usize_to_nat` at `literalIds.bigUSizeToNat` is the external of the
contract of `NatArith.family` (`ExternalTarget`), at every runtime that includes the contracts of
the family at a ghost with the frame law, the Clight1 `lean_usize_to_nat` of LP64, whose parameter
`n` differs from its two temporaries, called from `memory` on every `size_t` word `n` at or above
`2 ^ 63`, where the ghost admits the contracts in every memory that preserves the blocks of
`memory`, returns a value that the ghost reads in the final memory as `n.toNat`
(`CallReturnsNat`): the comparison `n <= LEAN_MAX_SMALL_NAT` is false and the large branch calls
`lean_big_usize_to_nat`. -/
theorem usizeToNat_big_callReturn (initIds : InitializationHeaderClight.Identifiers)
    {literalIds : LiteralInlineClight.Identifiers}
    (parameter_ne_first : literalIds.parameter ≠ literalIds.firstCallTemporary)
    (parameter_ne_second : literalIds.parameter ≠ literalIds.secondCallTemporary)
    (bigTarget : ExternalTarget program (usizeToNat initIds literalIds) literalIds.bigUSizeToNat
      (Contract.NatArith.family.entry .usizeToNat).external
      [LiteralInlineClight.sizeType LP64ClightContext.context]
      (LiteralInlineClight.objectPointerType LP64ClightContext.context)
      Clight.defaultCallingConvention)
    {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {n : UInt64} (large : Source.Model.bound ≤ n.toNat)
    (memory : Memory.State)
    (admitted : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later) :
    CallReturnsNat program runtime ghost (usizeToNat initIds literalIds) [.long n] memory
      n.toNat := by
  have parameters := Clight1.LiteralHeader.usizeToNatFunction_parameters
    LP64ClightContext.context initIds literalIds
  have byValue : ∀ parameter ∈ (usizeToNat initIds literalIds).parameters,
      ClightSemantics.ByValueType parameter.2 := fun _ member => by
    simp only [parameters, List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    exact .long _ _
  have namesNodup : (((usizeToNat initIds literalIds).parameters ++
      (usizeToNat initIds literalIds).variables).map Prod.fst).Nodup := by
    simp
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (usizeToNat initIds literalIds) [.long n] memory namesNodup byValue
      (by rw [parameters]; rfl)
  have bodyPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  obtain ⟨result, callMemory, external, returns⟩ :=
    Contract.NatArith.family.call_returns contracts (admitted bodyMemory bodyPreservation)
      (s := .usizeToNat) (arguments := [.long n]) ⟨n, rfl, large, rfl⟩ trivial
  have outcome : Contract.NatArith.Returns ghost bodyMemory .built n.toNat result callMemory :=
    returns
  have back := Contract.NatArith.natOf_of_returns outcome
  obtain ⟨-, rfl, allocation, -, -, count, writable⟩ : Source.Model.bound ≤ n.toNat ∧
      Contract.Allocates ghost bodyMemory (n.toNat : Int) result callMemory := by
    rcases outcome with ⟨fits, -, -⟩ | big
    · exact absurd large (Nat.not_le.mpr fits)
    · exact big
  have callPreservation : bodyMemory.PreservesExistingBlocks callMemory :=
    allocation.preservesExistingBlocks
  have castN : ∀ m : Memory.State, (clightModel program runtime).cast (.long n)
      (LiteralInlineClight.sizeType LP64ClightContext.context)
      (LiteralInlineClight.sizeType LP64ClightContext.context) m = some (.long n) :=
    fun _ => rfl
  obtain ⟨parameterRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (identifier := literalIds.parameter)
    (type := LiteralInlineClight.sizeType LP64ClightContext.context) (value := .long n)
    (by rw [parameters]; exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.long _ _) castN)
  let bigFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      bigTarget.namesNodup bigTarget.member locals (entry.localAbsent bigTarget.absent)
  have invariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  have injective : locals.BlocksInjective :=
    Memory.functionEntry_localBlocksInjective program runtime entry
  obtain ⟨finalMemory, freeLocals⟩ :=
    Memory.LocalAllocationInvariant.freeLocalsExists (runtime := runtime)
      (invariant.ofPreservesExistingBlocks callPreservation) injective
  have notFreed : ∀ range ∈ (clightModel program runtime).blocksOfLocals locals,
      bodyMemory.nextBlock ≠ range.1 := by
    intro range member same
    obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
    exact bodyMemory.validBlock_ne_nextBlock _ (invariant.blockValid lookup) same.symm
  have argument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals temps bodyMemory
        [.variable literalIds.parameter (LiteralInlineClight.sizeType LP64ClightContext.context)]
        [LiteralInlineClight.sizeType LP64ClightContext.context] [.long n] :=
    fun _ => .cons parameterRead.evaluation (castN bodyMemory) .nil
  have above : ¬ FixedWord.unsignedLessEqual n Clight1Literal.smallNatLimitWord = true := by
    have fit : 2 ^ 63 - 1 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by decide))
    have limit : Clight1Literal.smallNatLimitWord.toNat = 2 ^ 63 - 1 :=
      (UInt64.toNat_ofNat' (n := 2 ^ 63 - 1)).trans (Nat.mod_eq_of_lt fit)
    show ¬ decide (n.toNat ≤ Clight1Literal.smallNatLimitWord.toNat) = true
    rw [limit]
    have : Source.Model.bound = 2 ^ 63 := rfl
    simp only [decide_eq_true_eq]
    omega
  have compare : (clightModel program runtime).binary .lessEqual (.long n)
      (LiteralInlineClight.sizeType LP64ClightContext.context)
      (.long Clight1Literal.smallNatLimitWord)
      (LiteralInlineClight.sizeType LP64ClightContext.context) bodyMemory =
        some (.int Word32.zero) := by
    simp [clightModel, Scalar.binary, Scalar.compare, Scalar.binaryArithmetic,
      Scalar.evaluateWord, Scalar.cast, Scalar.valueOfBool, Scalar.compareWord,
      LiteralInlineClight.sizeType, InitializationHeaderClight.sizeType,
      LP64ClightContext.context, Surface.TargetModel.lp64, Surface.IntegerModel.lp64,
      typeConversion, removeAttributes, changeAttributes, classifyCompare,
      classifyBinaryArithmetic, binaryArithmeticType, classifyCast,
      Scalar.comparisonOfOperation, above]
  have condition : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals temps bodyMemory
        (Clight1.LiteralHeader.smallNatCondition LP64ClightContext.context literalIds)
        (.int Word32.zero) := fun _ => by
    apply EvalExpr.binary parameterRead.evaluation
    · apply EvalExpr.binary (Clight1.LiteralExecution.evaluateSizeMaximum _ _ _) .constInt
      rw [Clight1.LiteralExecution.sizeMaximumExpression_type]
      exact Clight1Literal.sizeMaximum_shiftRight program runtime bodyMemory
    · rw [Clight1.LiteralExecution.smallNatLimitExpression_type]
      exact compare
  have conditionFalse : (clightModel program runtime).boolValue (.int Word32.zero)
      LiteralInlineClight.signedIntType bodyMemory = some false := rfl
  have bigSteps : ∀ (caller : Clight.Function) (temporary : Clight.Ident)
      (locals : LocalEnvironment (clightModel program runtime))
      (temps : TempEnvironment (clightModel program runtime))
      (continuation : Continuation (clightModel program runtime)),
      Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.external (Contract.NatArith.family.entry .usizeToNat).external
            [LiteralInlineClight.sizeType LP64ClightContext.context]
            (LiteralInlineClight.objectPointerType LP64ClightContext.context)
            Clight.defaultCallingConvention) [.long n]
          (.call (some temporary) caller locals temps continuation) bodyMemory)
        [runtime.emptyTrace, (clightModel program runtime).emptyTrace]
        (.executing caller .skip continuation locals (temps.set temporary _)
          callMemory) :=
    fun _ _ _ _ _ => .cons (.externalFunction external) (.cons .returnState (.refl _))
  have classifyBig : (clightModel program runtime).classifyFunction
      (InitializationHeaderClight.boxFunctionType LP64ClightContext.context) =
        some ([LiteralInlineClight.sizeType LP64ClightContext.context],
          LiteralInlineClight.objectPointerType LP64ClightContext.context,
          Clight.defaultCallingConvention) := rfl
  have returnCast : (clightModel program runtime).cast (.pointer bodyMemory.nextBlock Offset.zero)
      (LiteralInlineClight.objectPointerType LP64ClightContext.context)
      (usizeToNat initIds literalIds).returnType callMemory =
        some (.pointer bodyMemory.nextBlock Offset.zero) := rfl
  have body := Clight1.LiteralHeader.usizeToNatFunction_body LP64ClightContext.context initIds
    literalIds parameter_ne_first parameter_ne_second
  have finalPreservation : memory.PreservesExistingBlocks finalMemory :=
    (bodyPreservation.trans callPreservation).freeList
      (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) freeLocals
  have reading : ghost.natOf finalMemory (.pointer bodyMemory.nextBlock Offset.zero) =
      some n.toNat := by
    have agrees := framed.agrees
      (callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals)
    simp only [MpzGhost.natOf, ite_true] at back ⊢
    rw [agrees]
    exact back
  have freed := callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals
  refine ⟨_, finalMemory, finalPreservation, reading, fun _ =>
    ⟨bodyMemory.nextBlock, rfl, bodyPreservation.frontierMonotone, ?_, ?_, ?_⟩, ?_⟩
  · rw [Memory.State.nextBlock_freeList freeLocals]
    exact allocation.freshBlockValid
  · unfold DecRef.CountAt at count ⊢
    rw [← freed.load]
    exact count
  · rw [← freed.validAccess .int32 0 .writable]
    exact writable
  intro caller target callerLocals callerTemps continuation
  apply Exists.intro
  clight_steps [entry, body, condition, conditionFalse, classifyBig, bigFunction.evaluation,
    bigFunction.findFunction, argument, bigSteps, returnCast, freeLocals]

/-- **`lean_nat_add` on two tagged words whose sum overflows, under the contract of
`lean_big_usize_to_nat`.** Under the premises of `NatAdd.computes_natAdd_small`, with the
external of the contract of `lean_big_usize_to_nat` at `literalIds.bigUSizeToNat`, at a runtime
that includes the contracts of `NatArith.family` at a ghost with the frame law, the call of the
Clight1 `lean_nat_add` from `memory` on the tagged words of `a, b < 2 ^ 63` with `a + b ≥ 2 ^ 63`,
where the ghost admits the contracts in every memory that preserves the blocks of `memory`,
returns a value that the ghost reads in the final memory as `a + b` (`CallReturnsNat`): both
arguments are scalars, `lean_unbox` reads them, and `lean_usize_to_nat` of their sum calls
`lean_big_usize_to_nat` (`usizeToNat_big_callReturn`). -/
theorem natAdd_overflow_callReturn {ids : NatAddClight.Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (initIds : InitializationHeaderClight.Identifiers)
    {literalIds : LiteralInlineClight.Identifiers}
    (first_ne_second : ids.first ≠ ids.second)
    (unbox_ne : ids.firstUnboxTemporary ≠ ids.secondUnboxTemporary)
    (parameter_ne_first : literalIds.parameter ≠ literalIds.firstCallTemporary)
    (parameter_ne_second : literalIds.parameter ≠ literalIds.secondCallTemporary)
    (isScalarTarget : ExternalTarget program
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids) ids.unbox
      (objectPointer headerIds))
    (usizeTarget : CallTarget program
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids)
      ids.usizeToNat (usizeToNat initIds literalIds))
    (bigUSizeTarget : ExternalTarget program (usizeToNat initIds literalIds)
      literalIds.bigUSizeToNat (Contract.NatArith.family.entry .usizeToNat).external
      [LiteralInlineClight.sizeType LP64ClightContext.context]
      (LiteralInlineClight.objectPointerType LP64ClightContext.context)
      Clight.defaultCallingConvention)
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {a b : Nat} (firstSmall : a < Source.Model.bound)
    (secondSmall : b < Source.Model.bound) (overflow : Source.Model.bound ≤ a + b)
    (memory : Memory.State)
    (admitted : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later) :
    CallReturnsNat program runtime ghost
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids)
      [.long (taggedWord a), .long (taggedWord b)] memory (a + b) := by
  have bound : Source.Model.bound = 2 ^ 63 := rfl
  have parameters : (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids).parameters =
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)] := rfl
  have byValue : ∀ parameter ∈
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids).parameters,
      ClightSemantics.ByValueType parameter.2 := fun _ member => by
    simp only [parameters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact .pointer _ _
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids)
      [.long (taggedWord a), .long (taggedWord b)] memory
      (by simpa [NatAddClight.clight1NatAddFunction] using first_ne_second) byValue
      (by rw [parameters]; rfl)
  have bodyPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  have castX := castedValue_of_natOf (program := program) (runtime := runtime) headerIds
    (MpzGhost.natOf_taggedWord ghost bodyMemory firstSmall)
  have castY := castedValue_of_natOf (program := program) (runtime := runtime) headerIds
    (MpzGhost.natOf_taggedWord ghost bodyMemory secondSmall)
  obtain ⟨firstRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (identifier := ids.first) (type := objectPointer headerIds) (value := .long (taggedWord a))
    (by rw [parameters]; exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) castX)
  obtain ⟨secondRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (identifier := ids.second) (type := objectPointer headerIds) (value := .long (taggedWord b))
    (by rw [parameters]; exact .tail _ _ _ (.head _ _))
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) castY)
  obtain ⟨_, _, unboxEval, unboxFind, unboxFundef, firstMemory, firstPreservation, firstCall⟩ :=
    unboxCall.steps (entry.localAbsent unboxCall.absent) (taggedWord a) bodyMemory
  obtain ⟨_, _, unboxAgainEval, unboxAgainFind, unboxAgainFundef, secondMemory,
      secondPreservation, secondCall⟩ :=
    unboxCall.steps (entry.localAbsent unboxCall.absent) (taggedWord b) firstMemory
  have secondAgain :=
    Laws.LocalRead.afterEntryPreservation entry secondRead firstPreservation
  have firstUnboxed : taggedWord a >>> 1 = UInt64.ofNat a :=
    Contract.OfNat.taggedWord_shiftRight firstSmall
  have secondUnboxed : taggedWord b >>> 1 = UInt64.ofNat b :=
    Contract.OfNat.taggedWord_shiftRight secondSmall
  have firstWord : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have secondWord : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)
  have sumWord : (UInt64.ofNat a + UInt64.ofNat b).toNat = a + b := by
    rw [UInt64.toNat_add, firstWord, secondWord]
    exact Nat.mod_eq_of_lt (by first | omega | (simp only [UInt64.size]; omega))
  have toSecond := bodyPreservation.trans (firstPreservation.trans secondPreservation)
  obtain ⟨result, callMemory, callPreservation, back, fresh, usizeRun⟩ :=
    usizeToNat_big_callReturn initIds parameter_ne_first parameter_ne_second bigUSizeTarget
      contracts framed (n := UInt64.ofNat a + UInt64.ofNat b) (by rw [sumWord]; exact overflow)
      secondMemory fun later preserved => admitted later (toSecond.trans preserved)
  rw [sumWord] at back fresh
  obtain ⟨block, rfl, above, below, count, writable⟩ := fresh overflow
  have frameCall := firstPreservation.trans (secondPreservation.trans callPreservation)
  obtain ⟨finalMemory, freeLocals, finalPreservation⟩ :=
    Memory.functionEntry_freeLocalsAfterPreservation program runtime entry frameCall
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
  have reading : ghost.natOf finalMemory (.pointer block Offset.zero) = some (a + b) := by
    have agrees := framed.agrees
      (callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals)
    simp only [MpzGhost.natOf, ite_true] at back ⊢
    rw [agrees]
    exact back
  have freed := callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals
  refine ⟨_, finalMemory, finalPreservation, reading, fun _ =>
    ⟨block, rfl, Nat.le_trans toSecond.frontierMonotone above, ?_, ?_, ?_⟩, ?_⟩
  · rw [Memory.State.nextBlock_freeList freeLocals]
    exact below
  · unfold DecRef.CountAt at count ⊢
    rw [← freed.load]
    exact count
  · rw [← freed.validAccess .int32 0 .writable]
    exact writable
  rw [firstUnboxed] at firstCall
  rw [secondUnboxed] at secondCall
  have firstSteps := fun caller temporary callerLocals callerTemps continuation =>
    (firstCall caller temporary callerLocals callerTemps continuation).choose_spec
  have secondSteps := fun caller temporary callerLocals callerTemps continuation =>
    (secondCall caller temporary callerLocals callerTemps continuation).choose_spec
  have usizeSteps := fun caller temporary callerLocals callerTemps continuation =>
    (usizeRun caller temporary callerLocals callerTemps continuation).choose_spec
  let isScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      isScalarTarget.namesNodup isScalarTarget.member locals
      (entry.localAbsent isScalarTarget.absent)
  let usizeFunction :=
    (Laws.globalEnvironment program runtime secondMemory).resolveFunctionMember
      usizeTarget.namesNodup usizeTarget.member locals (entry.localAbsent usizeTarget.absent)
  have usizeType : NatToIntClight.bigType (objectPointer headerIds) =
      functionType (usizeToNat initIds literalIds) := by
    rw [← boxPointer]
    rfl
  have usizeEval : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExpr (clightModel program runtime) locals temps secondMemory
        (.variable ids.usizeToNat (NatToIntClight.bigType (objectPointer headerIds)))
        usizeFunction.value := fun temps => by
    rw [usizeType]
    exact usizeFunction.evaluation temps
  have usizeFundef : fundefType (.internal (usizeToNat initIds literalIds)) =
      .function [ScalarClight.uint64Type] (objectPointer headerIds)
        Clight.defaultCallingConvention := usizeType.symm
  have classifyIsScalar : (clightModel program runtime).classifyFunction
      (NatCompareClight.isScalarType (objectPointer headerIds)) =
        some ([objectPointer headerIds], ScalarClight.uint8Type,
          Clight.defaultCallingConvention) := rfl
  have classifyUnbox : (clightModel program runtime).classifyFunction
      (NatCompareClight.unboxType (objectPointer headerIds)) =
        some ([objectPointer headerIds], ScalarClight.uint64Type,
          Clight.defaultCallingConvention) := rfl
  have classifyUsize : (clightModel program runtime).classifyFunction
      (NatToIntClight.bigType (objectPointer headerIds)) =
        some ([ScalarClight.uint64Type], objectPointer headerIds,
          Clight.defaultCallingConvention) := rfl
  have firstArgument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals temps bodyMemory
        [.variable ids.first (objectPointer headerIds)] [objectPointer headerIds]
        [.long (taggedWord a)] :=
    fun _ => .cons firstRead.evaluation (castX bodyMemory) .nil
  have secondArgument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals temps bodyMemory
        [.variable ids.second (objectPointer headerIds)] [objectPointer headerIds]
        [.long (taggedWord b)] :=
    fun _ => .cons secondRead.evaluation (castY bodyMemory) .nil
  have secondAgainArgument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals temps firstMemory
        [.variable ids.second (objectPointer headerIds)] [objectPointer headerIds]
        [.long (taggedWord b)] :=
    fun _ => .cons secondAgain.evaluation (castY firstMemory) .nil
  have sumArgument : ∀ temps : TempEnvironment (clightModel program runtime),
      EvalExprList (clightModel program runtime) locals
        ((temps.set ids.firstUnboxTemporary (.long (UInt64.ofNat a))).set
          ids.secondUnboxTemporary (.long (UInt64.ofNat b))) secondMemory
        [.binary .add (.tempVariable ids.firstUnboxTemporary ScalarClight.uint64Type)
          (.tempVariable ids.secondUnboxTemporary ScalarClight.uint64Type)
          ScalarClight.uint64Type] [ScalarClight.uint64Type]
        [.long (UInt64.ofNat a + UInt64.ofNat b)] :=
    fun _ => .cons (.binary (.temp (by
      simp only [TempEnvironment.set, unbox_ne, ↓reduceIte] <;> exact rfl))
      CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self rfl) rfl .nil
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
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids).returnType callMemory =
        some (.pointer block Offset.zero) := rfl
  have firstScalarSteps := fun (caller : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := Clight1FunctionEntry program runtime)
    (objectPointerType := objectPointer headerIds) (memory := bodyMemory)
    (isScalar.call (.tagged (memory := bodyMemory) (IsScalarRuntimeLayer.taggedWord_odd a)))
    caller ids.firstScalarTemporary
  have secondScalarSteps := fun (caller : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := Clight1FunctionEntry program runtime)
    (objectPointerType := objectPointer headerIds) (memory := bodyMemory)
    (isScalar.call (.tagged (memory := bodyMemory) (IsScalarRuntimeLayer.taggedWord_odd b)))
    caller ids.secondScalarTemporary
  have body : (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids).body =
      NatAddClight.addStatement (objectPointer headerIds) ids
        (.variable ids.first (objectPointer headerIds))
        (.variable ids.second (objectPointer headerIds)) := rfl
  simp only [NatAddClight.addStatement, NatAddClight.smallStatement] at body
  intro caller target callerLocals callerTemps continuation
  apply Exists.intro
  clight_steps [entry, body, classifyIsScalar, isScalarFunction.evaluation,
    isScalarFunction.findFunction, firstArgument, firstScalarSteps, answerTrue, secondArgument,
    secondScalarSteps, bothEval, bothTrue, classifyUnbox, unboxEval, unboxFind,
    unboxFundef, firstSteps, unboxAgainEval, unboxAgainFind, unboxAgainFundef, secondAgainArgument,
    secondSteps, classifyUsize, usizeEval, usizeFunction.findFunction, usizeFundef, sumArgument,
    usizeSteps, returnCast, freeLocals]

/-- **`lean_nat_add` on every pair of numbers, under the contracts.** Under the premises of
`NatArithFast.computes_natAdd_inline_fast`, `natAdd_overflow_callReturn` and
`natAdd_big_callReturn`, on every `x` and `y` that the ghost reads as `a` and `b` in every memory
that preserves the blocks of `memory`, the call of the Clight1 `lean_nat_add` returns a value
that the ghost reads in the final memory as `a + b`. Two tagged words whose sum is below `2 ^ 63`
take the fast path; two tagged words with a larger sum call `lean_big_usize_to_nat` through
`lean_usize_to_nat`; every other pair is a `HeapPair` and calls `lean_nat_big_add`. -/
theorem natAdd_callReturn {ids : NatAddClight.Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (initIds : InitializationHeaderClight.Identifiers)
    {literalIds : LiteralInlineClight.Identifiers}
    (first_ne_second : ids.first ≠ ids.second)
    (unbox_ne : ids.firstUnboxTemporary ≠ ids.secondUnboxTemporary)
    (parameter_ne_first : literalIds.parameter ≠ literalIds.firstCallTemporary)
    (parameter_ne_second : literalIds.parameter ≠ literalIds.secondCallTemporary)
    (isScalarTarget : ExternalTarget program
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids) ids.unbox
      (objectPointer headerIds))
    (usizeTarget : CallTarget program
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids)
      ids.usizeToNat (usizeToNat initIds literalIds))
    (boxTarget : CallTarget program (usizeToNat initIds literalIds) initIds.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context initIds))
    (bigUSizeTarget : ExternalTarget program (usizeToNat initIds literalIds)
      literalIds.bigUSizeToNat (Contract.NatArith.family.entry .usizeToNat).external
      [LiteralInlineClight.sizeType LP64ClightContext.context]
      (LiteralInlineClight.objectPointerType LP64ClightContext.context)
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids)
      ids.big (Contract.NatArith.family.entry (.big .add)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) {x y : Value} {a b : Nat} (memory : Memory.State)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) :
    CallReturnsNat program runtime ghost
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids) [x, y] memory (a + b) := by
  obtain ⟨-, readX, readY⟩ := reads memory (Memory.State.PreservesExistingBlocks.refl memory)
  have big := fun (heap : HeapPair x y) =>
    natAdd_big_callReturn first_ne_second isScalarTarget bigTarget isScalar contracts framed heap
      memory reads
  rcases tagged_or_heapPair readX readY with ⟨fa, fb, rfl, rfl⟩ | heap
  · by_cases small : a + b < Source.Model.bound
    · have fast : Contract.NatArith.add.fastPath (taggedWord a) (taggedWord b) =
          some (taggedWord (a + b)) := by
        rw [Contract.NatArith.fastPath_tagged .add fa fb,
          ite_eq_left (show Contract.NatArith.add.apply a b < Source.Model.bound from small)]
        rfl
      obtain ⟨finalMemory, preservation, run⟩ :=
        (NatArithFast.computes_natAdd_inline_fast initIds first_ne_second unbox_ne
          parameter_ne_first parameter_ne_second isScalarTarget unboxCall usizeTarget
          boxTarget boxPointer isScalar (memory := memory) (finalMemory := memory)
          ⟨_, _, _, rfl, rfl, MpzGhost.taggedWord_odd fa, MpzGhost.taggedWord_odd fb, fast,
            rfl, rfl⟩).callReturn memory
      exact ⟨_, finalMemory, preservation, MpzGhost.natOf_taggedWord _ _ small,
        fun large => absurd small (Nat.not_lt.mpr large), run⟩
    · exact natAdd_overflow_callReturn initIds first_ne_second unbox_ne parameter_ne_first
        parameter_ne_second isScalarTarget unboxCall usizeTarget bigUSizeTarget boxPointer
        isScalar contracts framed fa fb (Nat.not_lt.mp small) memory
        fun later preserved => (reads later preserved).1
  · exact big heap

end CertiLean.Tactic.Header.NatArithBig
