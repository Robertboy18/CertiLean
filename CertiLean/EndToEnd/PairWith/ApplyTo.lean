/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.PairWith.Pair

/-!
# The closed run of `applyTo`

`applyTo f y := f y` of `EndToEnd.PairWith` is emitted as `x = lean_apply_1(f, y); return x;`. Its
lowered Clight function `applyToLowered.function` is `applyToFunction` (`applyToLowered_function`,
by the kernel): two object-pointer parameters, one object-pointer local for the result, one
temporary for the result of the call, and the body
`L: { { skip; t = lean_apply_1(f, y); } x = t; } { skip; return x; }`.

In the concrete model over `applyDispatcher`, whose `lean_apply_1` runs the exclusive saturating
case of a closure over the dispatcher runtime (`ClosureApplicationRuntimeLayer`), the function
runs to completion on a closure block that is exclusive and saturated by the argument:

* `applyTo_steps`: from the calling state on a closure block valid in the calling memory and an
  argument, the entry gives a memory at the call of `lean_apply_1` that preserves every block of
  the calling memory; for the free of the closure block there, followed by every silent run of the
  closure's function under the stop continuation that leaves the fresh local blocks of `applyTo`
  unchanged, `applyTo` returns the callee's result to every continuation with only empty traces, in
  a memory that agrees with the callee's final memory on every block valid in the calling memory and
  on every block not valid at the call.
* `closure_applyTo`: on the closure `pap pair x` that `pairWith` allocates and sets
  (`closure_applyOneCall`), from every memory that agrees with the memory after the setter on the
  closure block, the hypotheses of `applyTo_steps` hold: the free of the closure succeeds, and
  `pair`'s own run (`pair_steps`) from the memory after it is the callee's run, so `applyTo` returns
  the pointer to `pair`'s fresh constructor object, whose fields are `x` and the argument in the
  final memory.

The frame lemmas used on the way are general:

* `Memory.LocalAllocationInvariant.ofAgreesAt_of_le` (of `Simulation/Concrete/Data/Release`):
  the local allocation invariant survives a memory change that does not lower the frontier and
  leaves every local block unchanged;
* `closureArgumentLoads_congr`, `ApplyExclusiveCall.of_agreesAt`: the exclusive saturating case
  of `lean_apply_1` survives a memory change that leaves the closure block unchanged.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The loads of the fixed arguments of a closure block are the same in two memories that agree on
the block. -/
theorem closureArgumentLoads_congr {memory later : Memory.State} {block : Block}
    (agreement : memory.AgreesAt later block) (index count : Nat) :
    closureArgumentLoads memory block index count =
      closureArgumentLoads later block index count := by
  induction count generalizing index with
  | zero => rfl
  | succ count inductionHypothesis =>
      simp only [closureArgumentLoads, agreement.load, inductionHypothesis]

/-- The exclusive saturating case of `lean_apply_n` on a closure block, at every fixed arity, holds
in every memory that agrees with `memory` on the block. -/
theorem ApplyExclusiveCall.of_agreesAt {memory later : Memory.State} {block : Block}
    {applied : List Value} {callee : Value} {arguments : List Value} {fixedCount : Nat}
    (call :
      ApplyExclusiveCall memory (.pointer block Offset.zero) applied callee arguments
        fixedCount)
    (agreement : memory.AgreesAt later block) :
    ApplyExclusiveCall later (.pointer block Offset.zero) applied callee arguments
      fixedCount := by
  obtain ⟨bound, closureBlock, fixed, closure_eq, countRead, tagRead, arityRead, fixedCountRead,
    functionRead, loads, arguments_eq⟩ := call
  cases closure_eq
  exact ⟨bound, block, fixed, rfl, (agreement.load _ _).symm.trans countRead,
    tagRead.of_load_eq (agreement.load _ _).symm,
    (agreement.load _ _).symm.trans arityRead, (agreement.load _ _).symm.trans fixedCountRead,
    (agreement.load _ _).symm.trans functionRead,
    (closureArgumentLoads_congr agreement 0 fixedCount).symm.trans loads, arguments_eq⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd.PairWith

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open ClosureApplicationRuntimeLayer (applyOneArity)

/-! ## The lowered function -/

/-- The identifier of the first parameter of `applyTo`'s C function, the closure. -/
def applyToClosureParameter : Clight.Ident :=
  match applyToLowered.function.parameters with
  | (closure, _) :: _ => closure
  | [] => .one

/-- The identifier of the second parameter of `applyTo`'s C function, the argument. -/
def applyToArgumentParameter : Clight.Ident :=
  match applyToLowered.function.parameters with
  | _ :: (argument, _) :: _ => argument
  | _ => .one

/-- The identifier of the local of `applyTo`'s C function that holds the result. -/
def applyToResultLocal : Clight.Ident :=
  match applyToLowered.function.variables with
  | (result, _) :: _ => result
  | [] => .one

/-- The identifier of the temporary of `applyTo`'s C function that receives the call's result. -/
def applyToTemporary : Clight.Ident :=
  match applyToLowered.function.temporaries with
  | (temporary, _) :: _ => temporary
  | [] => .one

/-- The label of the body of `applyTo`'s C function. -/
def applyToLabel : Clight.Ident :=
  match applyToLowered.function.body with
  | .label label _ => label
  | _ => .one

/-- The CompCert identifier of `lean_apply_1` in the LP64 context. -/
def applyOneIdentifier : Clight.Ident :=
  (clightContext.identifier
    (ClosureApplicationHeaderClight.fixedSpec clightContext applyOneArity).name).getD .one

/--
`applyTo`'s C function: `lean_object * applyTo(lean_object * f, lean_object * y)` with the local
`x` and the temporary `t`, whose body is
`L: { { skip; t = lean_apply_1(f, y); } x = t; } { skip; return x; }`.
-/
def applyToFunction : Clight.Function where
  returnType := RuntimeHeaderClight.objectPointerType clightContext
  callingConvention := Clight.defaultCallingConvention
  parameters :=
    [(applyToClosureParameter, RuntimeHeaderClight.objectPointerType clightContext),
      (applyToArgumentParameter, RuntimeHeaderClight.objectPointerType clightContext)]
  variables := [(applyToResultLocal, RuntimeHeaderClight.objectPointerType clightContext)]
  temporaries := [(applyToTemporary, RuntimeHeaderClight.objectPointerType clightContext)]
  body :=
    .label applyToLabel
      (.sequence
        (.sequence
          (.sequence .skip
            (.call (some applyToTemporary)
              (.variable applyOneIdentifier
                (ClosureApplicationHeaderClight.fixedFunctionType clightContext applyOneArity))
              [.variable applyToClosureParameter
                  (RuntimeHeaderClight.objectPointerType clightContext),
                .variable applyToArgumentParameter
                  (RuntimeHeaderClight.objectPointerType clightContext)]))
          (.assign
            (.variable applyToResultLocal (RuntimeHeaderClight.objectPointerType clightContext))
            (.tempVariable applyToTemporary
              (RuntimeHeaderClight.objectPointerType clightContext))))
        (.sequence .skip
          (.return
            (some
              (.variable applyToResultLocal
                (RuntimeHeaderClight.objectPointerType clightContext))))))

/-- The lowering of `applyTo` is `applyToFunction`. -/
theorem applyToLowered_function : applyToLowered.function = applyToFunction := by
  kernel_rfl

/-- The parameters and the local of `applyToFunction` have distinct identifiers. -/
theorem applyToFunction_namesNodup :
    ((applyToFunction.parameters ++ applyToFunction.variables).map Prod.fst).Nodup := by
  decide +kernel

/-- `lean_apply_1` is neither a parameter nor the local of `applyToFunction`. -/
theorem applyOneIdentifier_not_mem :
    applyOneIdentifier ∉ (applyToFunction.parameters ++ applyToFunction.variables).map Prod.fst := by
  decide +kernel

/-- Every certificate of `lean_apply_1` in the header of `pairWith`'s program names it by
`applyOneIdentifier`. -/
theorem applyOneIdentifier_eq
    (certificate :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate clightContext
        Config.lp64Facts.header applyOneArity) :
    certificate.identifier = applyOneIdentifier := by
  have computed :
      clightContext.identifier
          (ClosureApplicationHeaderClight.fixedSpec clightContext applyOneArity).name =
        some applyOneIdentifier := by
    kernel_rfl
  exact Option.some.inj (certificate.identifier_eq.symm.trans computed)

/-! ## The run -/

/--
The run of `applyTo`'s C function in the concrete model over `applyDispatcher`, on the closure
block `block`, valid in the calling memory `memory`, and the argument `argument`, an object-pointer
value (`CastedValue`), when `lean_apply_1(block, argument)` is the exclusive saturating case
(`ApplyExclusiveCall`) whose callee `callee` is the internal function `function` of
`checked` of the type through which `lean_apply_1` calls it.

The entry gives a memory `callMemory`, the memory of the call of `lean_apply_1`, that preserves
every block of `memory`. Then for the free of the closure block that takes `callMemory` to
`freedMemory`, and for every run of `function` in the model over `dispatcher checked` from its
calling state on `calleeArguments` in `freedMemory` under the stop continuation to the returning
state with the object-pointer value `result` in `returnMemory` with only empty traces, that does
not lower the frontier and leaves every block that is valid in `callMemory` and not in `memory`
(the parameters and the local of `applyTo`) unchanged, there is a memory `finalMemory` with the
frontier of `returnMemory` that agrees with `returnMemory` on every block valid in `memory` and on
every block not valid in `callMemory`, such that from the calling state of `applyToLowered.function`
on the closure and `argument` in `memory`, under any continuation, the function returns `result` in
`finalMemory` with only empty traces.
-/
theorem applyTo_steps
    (memory : Memory.State)
    {block : Block}
    (valid : memory.validBlock block)
    {argument callee : Value}
    {calleeArguments : List Value}
    {fixedCount : Nat}
    (argumentCasted :
      ClightSemantics.CastedValue (clightModel checked applyDispatcher)
        (RuntimeHeaderClight.objectPointerType clightContext) argument)
    (call :
      ApplyExclusiveCall memory (.pointer block Offset.zero) [argument] callee calleeArguments
        fixedCount)
    {function : Clight.Function}
    (calleeLookup :
      (clightModel checked (dispatcher checked)).findFunction callee =
        some (.internal function))
    (calleeType :
      ClightSemantics.functionType function =
        ClosureApplicationRuntimeLayer.calleeFunctionType (fixedCount + 1)) :
    ∃ callMemory : Memory.State,
      memory.PreservesExistingBlocks callMemory ∧
        ∀ {calleeTraces : List (clightModel checked (dispatcher checked)).Trace}
          {result : Value} {freedMemory returnMemory : Memory.State},
          ApplyOneExclusiveRelease (.pointer block Offset.zero) callMemory freedMemory →
          ClightSemantics.Steps (clightModel checked (dispatcher checked))
              (ClightSemantics.FunctionEntry1 (clightModel checked (dispatcher checked))
                (allocator checked (dispatcher checked)))
              (.calling (.internal function) calleeArguments .stop freedMemory) calleeTraces
              (.returning result .stop returnMemory) →
            (∀ calleeTrace ∈ calleeTraces, calleeTrace = (dispatcher checked).emptyTrace) →
            ClightSemantics.CastedValue (clightModel checked applyDispatcher)
              (RuntimeHeaderClight.objectPointerType clightContext) result →
            freedMemory.nextBlock.toNat ≤ returnMemory.nextBlock.toNat →
            (∀ fresh, ¬ memory.validBlock fresh → callMemory.validBlock fresh →
              freedMemory.AgreesAt returnMemory fresh) →
            ∃ finalMemory : Memory.State,
              (∀ existing, memory.validBlock existing →
                returnMemory.AgreesAt finalMemory existing) ∧
              (∀ fresh, ¬ callMemory.validBlock fresh →
                returnMemory.AgreesAt finalMemory fresh) ∧
              finalMemory.nextBlock = returnMemory.nextBlock ∧
              ∀ continuation : ClightSemantics.Continuation (clightModel checked applyDispatcher),
                ∃ traces : List (clightModel checked applyDispatcher).Trace,
                  ClightSemantics.Steps (clightModel checked applyDispatcher)
                      (ClightSemantics.FunctionEntry1 (clightModel checked applyDispatcher)
                        (allocator checked applyDispatcher))
                      (.calling (.internal applyToLowered.function)
                        [.pointer block Offset.zero, argument] continuation memory)
                      traces (.returning result continuation.callContinuation finalMemory) ∧
                    ∀ trace ∈ traces, trace = applyDispatcher.emptyTrace := by
  obtain ⟨certificate⟩ := applicationHeader
  rw [applyToLowered_function]
  obtain ⟨locals, temps, callMemory, entry⟩ :=
    functionEntry_nonempty checked applyDispatcher applyToFunction
      [.pointer block Offset.zero, argument] memory applyToFunction_namesNodup
      (by
        intro parameter member
        simp only [applyToFunction, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> exact .pointer _ _)
      rfl
  have entryPreservation : memory.PreservesExistingBlocks callMemory :=
    Memory.functionEntry_preservesExistingBlocks checked applyDispatcher entry
  refine ⟨callMemory, entryPreservation, ?_⟩
  intro calleeTraces result freedMemory returnMemory release run silent resultCasted frontier
    calleeFrame
  -- The parameters and the local.
  have blocksInjective : locals.BlocksInjective :=
    functionEntryLocalBlocksInjective checked applyDispatcher entry
  obtain ⟨closureBlock, closureLookup, closureDereference⟩ :=
    entry.parameterDereference (assignmentSeparation checked applyDispatcher) blocksInjective
      (.head _ _)
      ((pointerMemory checked applyDispatcher).pointerAssignmentReadback _ _ block Offset.zero)
  obtain ⟨argumentBlock, argumentLookup, argumentDereference⟩ :=
    entry.parameterDereference (assignmentSeparation checked applyDispatcher) blocksInjective
      (.tail _ _ _ (.head _ _))
      ((byValueAssignment checked applyDispatcher).byValueReadback (.pointer _ _) argumentCasted)
  obtain ⟨resultBlock, resultLookup⟩ :=
    entry.variableLookup (identifier := applyToResultLocal)
      (type := RuntimeHeaderClight.objectPointerType clightContext) (List.mem_singleton_self _)
  -- The call of `lean_apply_1`.
  have allocation :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel checked applyDispatcher)
        applyToFunction locals :=
    ⟨_, _, _, _, _, entry⟩
  have identifier_eq := applyOneIdentifier_eq certificate
  have target :=
    Concrete.Closure.applicationTarget_of_function_entry (temps := temps) (memory := callMemory)
      programCertificate checked checked_input applyDispatcher applyOneArity certificate allocation
      (by rw [identifier_eq]; exact applyOneIdentifier_not_mem)
  have evaluateFunction :
      ClightSemantics.EvalExpr (clightModel checked applyDispatcher) locals temps callMemory
        (.variable applyOneIdentifier
          (ClosureApplicationHeaderClight.fixedFunctionType clightContext applyOneArity))
        target.target.functionValue := by
    rw [← identifier_eq]
    exact target.target.evaluateFunction
  have findFunction :
      (clightModel checked applyDispatcher).findFunction target.target.functionValue =
        some (.external (ClosureApplicationRuntimeLayer.applyOneExternal clightContext)
          (List.replicate 2 (RuntimeHeaderClight.objectPointerType clightContext))
          (RuntimeHeaderClight.objectPointerType clightContext)
          Clight.defaultCallingConvention) := by
    rw [target.target.findFunction, target.calledFunction_eq]
    rfl
  have argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel checked applyDispatcher) locals temps callMemory
        [.variable applyToClosureParameter (RuntimeHeaderClight.objectPointerType clightContext),
          .variable applyToArgumentParameter
            (RuntimeHeaderClight.objectPointerType clightContext)]
        (List.replicate (applyOneArity.value + 1)
          (RuntimeHeaderClight.objectPointerType clightContext))
        [.pointer block Offset.zero, argument] :=
    .cons (.lvalue (.local closureLookup) closureDereference) rfl
      (.cons (.lvalue (.local argumentLookup) argumentDereference) (argumentCasted callMemory)
        .nil)
  have external :
      (clightModel checked applyDispatcher).externalCall
        (ClosureApplicationRuntimeLayer.applyOneExternal clightContext)
        [.pointer block Offset.zero, argument] callMemory (dispatcher checked).emptyTrace result
        returnMemory :=
    ClosureApplicationRuntimeLayer.exclusive_external rfl
      (call.of_agreesAt (entryPreservation.agrees block valid)) release calleeLookup calleeType run
      silent
  -- The frame of `applyTo` across the call.
  have entryInvariant :=
    Memory.functionEntry_localAllocationInvariant checked applyDispatcher entry
  have localFresh :
      ∀ {identifier localBlock type}, locals identifier = some (localBlock, type) →
        ¬ memory.validBlock localBlock := by
    intro identifier localBlock type lookup
    exact Memory.functionEntry_blocksOfLocalsFresh checked applyDispatcher entry
      (localBlock, 0, _)
      (List.mem_map.mpr ⟨(identifier, (localBlock, type)),
        (locals.elementsLookup identifier (localBlock, type)).mpr lookup, rfl⟩)
  have returnInvariant :
      Memory.LocalAllocationInvariant checked.composites locals returnMemory :=
    entryInvariant.ofAgreesAt_of_le
      (by rw [← release.nextBlock_eq]; exact frontier)
      (fun lookup =>
        (release.agreesAt_of_ne fun same => localFresh lookup (by rw [same]; exact valid)).trans
          (calleeFrame _ (localFresh lookup) (entryInvariant.blockValid lookup)))
  -- The store of the result and the free of the locals.
  obtain ⟨assignedMemory, assignment⟩ :=
    (Memory.LocalAllocationInvariant.toStoresAvailable (program := checked)
      (runtime := applyDispatcher) returnInvariant).scalar (value := result) (.pointer _ _)
      resultLookup
  have assignedInvariant :=
    Memory.LocalAllocationInvariant.assign (runtime := applyDispatcher) returnInvariant assignment
  obtain ⟨finalMemory, freed⟩ :=
    Memory.LocalAllocationInvariant.freeLocalsExists (runtime := applyDispatcher)
      assignedInvariant blocksInjective
  refine ⟨finalMemory, ?_, ?_, ?_, ?_⟩
  · intro existing existingValid
    exact (Memory.assignLocation_agreesAt_of_ne
        (fun same => localFresh resultLookup (by rw [← same]; exact existingValid))
        assignment).trans
      (Memory.State.freeList_agreesAt_of_blocks_ne
        (fun range member same =>
          Memory.functionEntry_blocksOfLocalsFresh checked applyDispatcher entry range member
            (same ▸ existingValid))
        freed)
  · intro fresh freshInvalid
    exact (Memory.assignLocation_agreesAt_of_ne
        (fun same => freshInvalid (by rw [same]; exact entryInvariant.blockValid resultLookup))
        assignment).trans
      (Memory.State.freeList_agreesAt_of_blocks_ne
        (entryInvariant.ne_of_mem_blocksOfLocals freshInvalid) freed)
  · exact (Memory.State.nextBlock_freeList freed).trans (Memory.nextBlock_assignLocation assignment)
  · intro continuation
    have assignLeft :
        ClightSemantics.EvalLValue (clightModel checked applyDispatcher) locals
          (temps.set applyToTemporary result) returnMemory
          (.variable applyToResultLocal (RuntimeHeaderClight.objectPointerType clightContext))
          resultBlock (clightModel checked applyDispatcher).zeroOffset
          (clightModel checked applyDispatcher).fullBitfield :=
      .local resultLookup
    have resultEvaluation :
        ClightSemantics.EvalExpr (clightModel checked applyDispatcher) locals
          (temps.set applyToTemporary result) assignedMemory
          (.variable applyToResultLocal (RuntimeHeaderClight.objectPointerType clightContext))
          result :=
      .lvalue (.local resultLookup)
        ((byValueAssignment checked applyDispatcher).byValueReadback (.pointer _ _) resultCasted
          assignment)
    have freeLocals :
        (clightModel checked applyDispatcher).freeLocals
          ((clightModel checked applyDispatcher).blocksOfLocals locals) assignedMemory
          finalMemory :=
      freed
    exact ⟨_, by
      clight_steps [entry, target.target.classify, evaluateFunction, argumentEvaluation,
        findFunction, external, assignLeft, resultCasted returnMemory, assignment,
        resultEvaluation, resultCasted assignedMemory, freeLocals], by
      intro trace member
      repeat refine (List.mem_cons.mp member).elim (fun same => same) (fun member => ?_)
      cases member⟩

/--
`applyTo` on the closure `pap pair x` of `pairWith`, for `x = .tagged payload` below the
small-natural bound and an argument `argument` that is a pointer or a 64-bit word, from every
memory `memory`, in the concrete model over `applyDispatcher`: `lean_alloc_closure(pair, 2, 1)`
gives the closure block `memory.nextBlock` in `allocatedMemory` (`closureAllocationMemory`) and
`lean_closure_set(p, 0, x)` stores `x` in `closureMemory` (`closureSetMemory`,
`closure_applyOneCall`). Then from every memory `callerMemory` in which the closure block is valid
and agrees with `closureMemory`: the entry of `applyTo` gives a memory `callMemory` that preserves
every block of `callerMemory`; the free of the closure block takes `callMemory` to `freedMemory`;
`pair`'s run on `[lean_box(payload), argument]` (`pair_steps`) returns from there, in a memory
`returnMemory` that preserves every block of `freedMemory`, a pointer to a block `pairBlock` that
is not valid in `callerMemory`; and there is a memory `finalMemory` with the frontier of
`returnMemory` that agrees with `returnMemory` on every block valid in `callerMemory`, in which
fields 0 and 1 of the object at `pairBlock` are `lean_box(payload)` and `argument`, such that
`applyTo` on the closure and `argument` from `callerMemory` returns `.pointer pairBlock 0` in
`finalMemory` to every continuation with only empty traces.
-/
theorem closure_applyTo (memory : Memory.State) {payload : Nat}
    (fits : payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    {argument : Value}
    (argumentShape :
      (∃ block offset, argument = .pointer block offset) ∨ ∃ bits, argument = .long bits) :
    ∃ allocatedMemory closureMemory : Memory.State,
      closureAllocationMemory memory (pairCode applyDispatcher ``pair) 2 1 =
          some allocatedMemory ∧
        closureSetMemory memory.nextBlock 0 [.long (taggedWord payload)] allocatedMemory =
          some closureMemory ∧
        ∀ callerMemory : Memory.State, closureMemory.AgreesAt callerMemory memory.nextBlock →
          callerMemory.validBlock memory.nextBlock →
          ∃ (callMemory freedMemory returnMemory finalMemory : Memory.State) (pairBlock : Block),
            ¬ callerMemory.validBlock pairBlock ∧
            Memory.dereference (RuntimeHeaderClight.objectPointerType clightContext) finalMemory
              pairBlock (Layout.constructorObjectFieldOffset 0) .full
              (.long (taggedWord payload)) ∧
            Memory.dereference (RuntimeHeaderClight.objectPointerType clightContext) finalMemory
              pairBlock (Layout.constructorObjectFieldOffset 1) .full argument ∧
            callerMemory.PreservesExistingBlocks callMemory ∧
            ApplyOneExclusiveRelease (.pointer memory.nextBlock Offset.zero) callMemory
              freedMemory ∧
            freedMemory.PreservesExistingBlocks returnMemory ∧
            (∀ existing, callerMemory.validBlock existing →
              returnMemory.AgreesAt finalMemory existing) ∧
            finalMemory.nextBlock = returnMemory.nextBlock ∧
            ∀ continuation : ClightSemantics.Continuation (clightModel checked applyDispatcher),
              ∃ traces : List (clightModel checked applyDispatcher).Trace,
                ClightSemantics.Steps (clightModel checked applyDispatcher)
                    (ClightSemantics.FunctionEntry1 (clightModel checked applyDispatcher)
                      (allocator checked applyDispatcher))
                    (.calling (.internal applyToLowered.function)
                      [.pointer memory.nextBlock Offset.zero, argument] continuation callerMemory)
                    traces
                    (.returning (.pointer pairBlock Offset.zero) continuation.callContinuation
                      finalMemory) ∧
                  ∀ trace ∈ traces, trace = applyDispatcher.emptyTrace := by
  obtain ⟨functionBlock, symbol⟩ := pair_symbol applyDispatcher
  obtain ⟨allocatedMemory, closureMemory, allocated, set, -, -, -, call, release⟩ :=
    closure_applyOneCall closureRuntimeIncludes_applyDispatcher (pairCode_pair symbol) memory
      fits argument
  have lookup :
      (clightModel checked (dispatcher checked)).findFunction (pairCode applyDispatcher ``pair) =
        some (.internal pairLowered.function) := by
    rw [pairCode_pair symbol]
    exact pair_findFunction symbol
  refine ⟨allocatedMemory, closureMemory, allocated, set, ?_⟩
  intro callerMemory callerAgreement valid
  obtain ⟨callMemory, entryPreservation, run⟩ :=
    applyTo_steps callerMemory valid
      (by intro _; exact Closure.cast_objectPointer_self argumentShape)
      (call.of_agreesAt callerAgreement) lookup pairLowered_functionType
  obtain ⟨freedMemory, freed⟩ :=
    release callMemory (callerAgreement.trans (entryPreservation.agrees _ valid))
  have freedValid : ∀ {block}, callMemory.validBlock block → freedMemory.validBlock block := by
    intro block blockValid
    simp only [Memory.State.validBlock] at blockValid ⊢
    rw [freed.nextBlock_eq]
    exact blockValid
  obtain ⟨pairBlock, returnMemory, pairFresh, pairPreservation, firstField, secondField,
      pairRun⟩ :=
    pair_steps (first := .long (taggedWord payload)) (second := argument) freedMemory
      (by intro _; exact Closure.cast_objectPointer_self (Or.inr ⟨_, rfl⟩))
      (by intro _; exact Closure.cast_objectPointer_self argumentShape)
  obtain ⟨calleeTraces, calleeRun, silent⟩ := pairRun .stop
  obtain ⟨finalMemory, agreement, freshAgreement, frontier, steps⟩ :=
    run freed calleeRun silent
      (by intro _; exact Closure.cast_objectPointer_self (Or.inl ⟨_, _, rfl⟩))
      pairPreservation.frontierMonotone
      (fun fresh _ freshValid => pairPreservation.agrees fresh (freedValid freshValid))
  have fieldAgreement : returnMemory.AgreesAt finalMemory pairBlock :=
    freshAgreement pairBlock fun pairValid => pairFresh (freedValid pairValid)
  exact ⟨callMemory, freedMemory, returnMemory, finalMemory, pairBlock,
    fun pairValid => pairFresh (freedValid (entryPreservation.validBlock pairValid)),
    (fieldAgreement.dereferenceLocation _ _ _).symm.trans firstField,
    (fieldAgreement.dereferenceLocation _ _ _).symm.trans secondField,
    entryPreservation, freed, pairPreservation, agreement, frontier, steps⟩

end CertiLean.EndToEnd.PairWith
