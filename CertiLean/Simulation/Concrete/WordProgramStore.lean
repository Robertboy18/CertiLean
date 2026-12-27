/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.WordProgram

/-! # Stores of word-call results

The Clight call of `lean_uint64_to_nat` on a word constant followed by the store of its result
into an object local, with the memory effects of the store, for a small (tagged) result and for a
large (allocated) one. -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.WordProgramBoundary

open Lean.Compiler.LCNF CertiLean.EmitC CertiLean.EmitC.Simulation Laws

variable {program : CheckedProgram}

local notation "ctx" => LP64ClightContext.context
local notation "objectType" => RuntimeHeaderClight.objectPointerType ctx
local notation "wordName" => LP64ClightContext.sourceIdentifier "lean_uint64_to_nat"

theorem storeObjectResult {program : CheckedProgram} {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)} {memory afterCall : Memory.State}
    (allocated : Memory.LocalAllocationInvariant program.composites locals memory) {identifier : Clight.Ident} {block : Block}
    (lookup : locals identifier = some (block, objectType)) (preserved : memory.PreservesExistingBlocks afterCall)
    (result : Value) (canonical : Scalar.CanonicalFor objectType result) :
    ∃ stored, Memory.assign program.composites objectType afterCall block Offset.zero .full result stored ∧
      stored.load .int64 block 0 = some result ∧ stored.nextBlock = afterCall.nextBlock ∧
      (∀ other, memory.validBlock other → other ≠ block → memory.AgreesAt stored other) ∧
      Memory.LocalAllocationInvariant program.composites locals stored := by
  have stillAllocated := allocated.ofPreservesExistingBlocks preserved
  obtain ⟨stored, store⟩ := afterCall.store_exists_of_validAccess .int64 block 0 result (stillAllocated.scalarWritable lookup rfl)
  have assigned : Memory.assign program.composites objectType afterCall block Offset.zero .full result stored := store
  refine ⟨stored, assigned, ?_, Memory.State.nextBlock_store store, ?_, stillAllocated.assign (runtime := runtime) assigned⟩
  · rw [Memory.State.load_store_same store, Memory.decode_encode_of_canonical (type := objectType) rfl canonical]
  · exact fun other old different => (preserved.agrees other old).trans (Memory.State.store_agreesAt_of_ne different store)

/-- The memory effect of a call that returns the tagged word of `value`, followed by its store
into `destination`: the call from `memory` to `afterCall` preserves existing blocks, and the
store from `afterCall` to `stored` writes and reads back the tagged word at offset 0, keeps the
frontier, leaves the other blocks of `memory` unchanged, and keeps the local allocation
invariant. -/
structure SmallWordStoreEffect (program : CheckedProgram) (locals : ClightSemantics.LocalEnvironmentData Block)
    (memory : Memory.State) (destination : Block) (value : Nat) (afterCall stored : Memory.State) : Prop where
  preserved : memory.PreservesExistingBlocks afterCall
  assigned : Memory.assign program.composites objectType afterCall destination Offset.zero .full
    (.long (Runtime.taggedWord value)) stored
  loaded : stored.load .int64 destination 0 = some (.long (Runtime.taggedWord value))
  frontier : stored.nextBlock = afterCall.nextBlock
  unchanged : ∀ other, memory.validBlock other → other ≠ destination → memory.AgreesAt stored other
  allocated : Memory.LocalAllocationInvariant program.composites locals stored

/-- Keep the actual store witness so source-state simulation can account for the changed destination. -/
theorem smallWordStoreUniform (boundary : WordProgramBoundary program) (runtime : Runtime.Interface)
    {value : Nat} (small : value < 2 ^ 63) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (memory : Memory.State)
    (absent : locals wordName = none)
    (allocated : Memory.LocalAllocationInvariant program.composites locals memory) (temporary : Clight.Ident)
    {identifier : Clight.Ident} {destinationBlock : Block} (lookup : locals identifier = some (destinationBlock, objectType))
    {left : Clight.Expr} (typed : left = .variable identifier objectType) :
    ∃ traces afterCall stored,
      (∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing caller (.sequence (.sequence .skip (.call (some temporary) WordNatural.functionExpression [WordNatural.argument value]))
          (.assign left (.tempVariable temporary objectType))) continuation locals temps memory) traces
        (.executing caller .skip continuation locals
          (temps.set temporary (.long (Runtime.taggedWord value))) stored)) ∧
      (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧
      SmallWordStoreEffect program locals memory destinationBlock value afterCall stored := by
  have fits : value < UInt64.size := Nat.lt_trans small (by decide)
  have roundtrip := UInt64.toNat_ofNat_of_lt' fits
  obtain ⟨traces, afterCall, returned, silent, preserved, _⟩ :=
    boundary.smallWordReturns runtime (word := UInt64.ofNat value) (by rwa [roundtrip]) memory
  rw [roundtrip] at returned
  let tagged := Value.long (Runtime.taggedWord value)
  obtain ⟨stored, assigned, loaded, frontier, otherBlocks, stillAllocated⟩ := storeObjectResult (runtime := runtime)
    allocated lookup preserved tagged trivial
  obtain ⟨call⟩ := boundary.wordCallResolution runtime locals temps memory absent value
  refine ⟨(clightModel program runtime).emptyTrace :: ([(clightModel program runtime).emptyTrace, (clightModel program runtime).emptyTrace, (clightModel program runtime).emptyTrace] ++
      (traces ++ [(clightModel program runtime).emptyTrace])) ++ [(clightModel program runtime).emptyTrace, (clightModel program runtime).emptyTrace],
    afterCall, stored, ?_, ?_, preserved, assigned, loaded, frontier, otherBlocks, stillAllocated⟩
  · intro continuation
    let waiting := ClightSemantics.Continuation.sequence (model := clightModel program runtime)
      (.assign left (.tempVariable temporary objectType)) continuation
    exact ClightSemantics.Steps.sequence_skip_resolved_call_result_assign (left := left)
      (continuation := continuation) (result := temporary) (converted := tagged) call
      (returned.toSteps.callReturn (some temporary) caller locals temps waiting)
      (by rw [typed]; exact .local lookup) (by rw [typed]; rfl) (by rw [typed]; exact assigned)
  · intro trace member
    by_cases empty : trace = (clightModel program runtime).emptyTrace
    · exact empty
    · exact silent trace (by simpa only [List.mem_cons, List.mem_append, List.not_mem_nil, empty,
        false_or, or_false] using member)

/-- Specialize the uniform store to a selected statement continuation. -/
theorem smallWordStore (boundary : WordProgramBoundary program) (runtime : Runtime.Interface)
    {value : Nat} (small : value < 2 ^ 63) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (absent : locals wordName = none)
    (allocated : Memory.LocalAllocationInvariant program.composites locals memory) (temporary : Clight.Ident)
    {identifier : Clight.Ident} {destinationBlock : Block} (lookup : locals identifier = some (destinationBlock, objectType))
    {left : Clight.Expr} (typed : left = .variable identifier objectType) :
    ∃ traces afterCall stored,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing caller (.sequence (.sequence .skip (.call (some temporary) WordNatural.functionExpression [WordNatural.argument value]))
          (.assign left (.tempVariable temporary objectType))) continuation locals temps memory) traces
        (.executing caller .skip continuation locals
          (temps.set temporary (.long (Runtime.taggedWord value))) stored) ∧
      (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧
      SmallWordStoreEffect program locals memory destinationBlock value afterCall stored := by
  obtain ⟨traces, afterCall, stored, run, silent, effect⟩ := boundary.smallWordStoreUniform runtime
    small caller locals temps memory absent allocated temporary lookup typed
  exact ⟨traces, afterCall, stored, run continuation, silent, effect⟩


/-- The memory effect of a call that returns a pointer to the fresh block `returned`, followed by
its store into `destination`: the call preserves existing blocks and allocates `returned` as its
last block, at or above the old frontier; the store writes and reads back the pointer at offset 0,
keeps the frontier, leaves the other blocks of `memory` unchanged, and keeps the local allocation
invariant. -/
structure WordStoreEffect (program : CheckedProgram) (locals : ClightSemantics.LocalEnvironmentData Block)
    (memory : Memory.State) (destination returned : Block) (afterCall stored : Memory.State) : Prop where
  preserved : memory.PreservesExistingBlocks afterCall
  bound : memory.nextBlock.toNat ≤ returned.toNat
  valid : afterCall.validBlock returned
  last : afterCall.nextBlock = FrontendHelpers.positiveSucc returned
  assigned : Memory.assign program.composites objectType afterCall destination Offset.zero .full (.pointer returned Offset.zero) stored
  loaded : stored.load .int64 destination 0 = some (.pointer returned Offset.zero)
  frontier : stored.nextBlock = afterCall.nextBlock
  unchanged : ∀ other, memory.validBlock other → other ≠ destination → memory.AgreesAt stored other
  allocated : Memory.LocalAllocationInvariant program.composites locals stored

/-- One allocation and store work under every outer statement continuation. -/
theorem largeWordStoreUniform (boundary : WordProgramBoundary program) (runtime : Runtime.Interface)
    (allocator : Runtime.Includes Runtime.WordNatRuntimeLayer.Call runtime)
    {value : Nat} (large : 2 ^ 63 ≤ value) (fits : value < UInt64.size) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (memory : Memory.State)
    (absent : locals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none)
    (allocated : Memory.LocalAllocationInvariant program.composites locals memory) (temporary : Clight.Ident)
    {identifier : Clight.Ident} {destinationBlock : Block} (lookup : locals identifier = some (destinationBlock, objectType))
    {left : Clight.Expr} (typed : left = .variable identifier objectType) :
    ∃ block afterCall stored,
      (∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing caller (.sequence (.sequence .skip (.call (some temporary) WordNatural.functionExpression [WordNatural.argument value]))
          (.assign left (.tempVariable temporary objectType))) continuation locals temps memory) (List.replicate 15 runtime.emptyTrace)
        (.executing caller .skip continuation locals (temps.set temporary (.pointer block Offset.zero)) stored)) ∧
      WordStoreEffect program locals memory destinationBlock block afterCall stored := by
  obtain ⟨block, afterCall, returned, preserved, bound, newValid, last⟩ := boundary.largeWordReturns runtime
    allocator (word := UInt64.ofNat value) (by rwa [UInt64.toNat_ofNat_of_lt' fits]) memory .stop
  let result := Value.pointer block Offset.zero
  obtain ⟨stored, assigned, loaded, frontier, other, stillAllocated⟩ := storeObjectResult (runtime := runtime)
    allocated lookup preserved result trivial
  obtain ⟨call⟩ := boundary.wordCallResolution runtime locals temps memory absent value
  refine ⟨block, afterCall, stored, ?_, preserved, bound, newValid, last, assigned, loaded, frontier, other, stillAllocated⟩
  intro continuation
  let waiting := ClightSemantics.Continuation.sequence (model := clightModel program runtime)
    (.assign left (.tempVariable temporary objectType)) continuation
  exact ClightSemantics.Steps.sequence_skip_resolved_call_result_assign (left := left)
    (continuation := continuation) (result := temporary) (converted := result) call
    (returned.callReturn (some temporary) caller locals temps waiting)
    (by rw [typed]; exact .local lookup) (by rw [typed]; rfl) (by rw [typed]; exact assigned)

/-- For `2 ^ 63 ≤ value < 2 ^ 64`, a program with a `WordProgramBoundary`, a runtime that includes
`WordNatRuntimeLayer.Call`, and locals that satisfy the local allocation invariant in `memory` and
have no local named `lean_uint64_to_nat`, the call of `lean_uint64_to_nat` on `value` and the store
of its result into the object local `identifier` take 15 silent steps under `continuation`, with
`WordStoreEffect` for the returned block. This is `largeWordStoreUniform` at one continuation. -/
theorem largeWordStore (boundary : WordProgramBoundary program) (runtime : Runtime.Interface)
    (allocator : Runtime.Includes Runtime.WordNatRuntimeLayer.Call runtime)
    {value : Nat} (large : 2 ^ 63 ≤ value) (fits : value < UInt64.size) (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (memory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (absent : locals (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") = none)
    (allocated : Memory.LocalAllocationInvariant program.composites locals memory) (temporary : Clight.Ident)
    {identifier : Clight.Ident} {destinationBlock : Block} (lookup : locals identifier = some (destinationBlock, objectType))
    {left : Clight.Expr} (typed : left = .variable identifier objectType) :
    ∃ block afterCall stored,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing caller (.sequence (.sequence .skip (.call (some temporary) WordNatural.functionExpression [WordNatural.argument value]))
          (.assign left (.tempVariable temporary objectType))) continuation locals temps memory) (List.replicate 15 runtime.emptyTrace)
        (.executing caller .skip continuation locals (temps.set temporary (.pointer block Offset.zero)) stored) ∧
      WordStoreEffect program locals memory destinationBlock block afterCall stored := by
  obtain ⟨block, afterCall, stored, run, effect⟩ := boundary.largeWordStoreUniform runtime allocator
    large fits caller locals temps memory absent allocated temporary lookup typed
  exact ⟨block, afterCall, stored, run continuation, effect⟩


end CertiLean.CompCert.V318.Concrete.WordProgramBoundary
