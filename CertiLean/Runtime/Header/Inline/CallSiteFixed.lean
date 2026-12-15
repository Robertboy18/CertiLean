/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.CallSiteSteps

/-!
# The steps of the closure route with fixed arguments

The closure route (`Tactic.Certify.ClosureRoute`) derives `CallsReturnOwned` for the body of a
root that allocates a closure of arity 1 with no fixed argument (`Runtime.Header.Inline.CallSiteSteps`).
The code of a closure in a nested `decide` goal (`fun b => decide (∀ c, p b c)`) is such a root
with parameters, and the closure it allocates has fixed arguments: the boxed values it closes
over, tagged scalar words, stored by `lean_closure_set`. This module states the steps of that
body:
* `CallsReturnOwned.callFromAt`, `assignedLocal_keep`: an internal call and an assignment before
  the allocation, from one memory to one memory (`Computes.calledMemory`, `assignedLocal`), whose
  frontier only grows (`Computes.le_calledMemory`, `le_assignedLocal`), so that the locals of the
  frame are not the closure block (`local_ne_of_le_nextBlock` of `CallSiteSteps`);
* `CallsReturnOwned.allocationFromAt`, `closureSetAt`, `ofClosureConstruction`: the allocation
  with `numFixed` fixed arguments, the stores of the fixed arguments into a closure under
  construction up to writes into other blocks (`ClosureConstruction`), and the closure object
  once every fixed argument is stored;
* `CallsReturnOwned.applySharedFixedAt`, `applyExclusiveFixedAt`: the shared and the exclusive
  `lean_apply_1` on an owned closure of arity `values.length + 1` with the tagged scalar fixed
  arguments `values` (`FixedIncrements.scalars`: the increments of `lean_apply_1` skip them),
  whose code `Computes` on `values ++ [argument]` at the quiet base runtime (`applies_extend`,
  `applies_extend_quiet`), and their cases with no fixed argument over the application layer,
  `CallsReturnOwned.applySharedAt` and `applyExclusiveAt` (`tagged_nil`);
* `RefCountRuntimeLayer.Includes.quiet`, `ClosureRuntimeLayer.Includes.quiet`: the
  reference-count and closure rules at the quiet runtime, at which the code of a closure runs.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- **The increments of tagged scalar fixed arguments keep the memory.** `lean_inc` skips a tagged
scalar word (the rule `scalar` of `FixedIncrements`), so on fixed arguments that are all odd
`.long` words the increments take every memory to itself. -/
theorem FixedIncrements.scalars {memory : Memory.State} :
    ∀ {values : List Value}, (∀ value ∈ values, ∃ word : UInt64, value = .long word ∧ word % 2 = 1) →
      FixedIncrements memory values memory
  | [], _ => .nil
  | _ :: _, tagged => by
    obtain ⟨word, rfl, odd⟩ := tagged _ List.mem_cons_self
    exact .scalar odd (FixedIncrements.scalars fun value member =>
      tagged value (List.mem_cons_of_mem _ member))

end CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer

namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318

/-- **The closure calls at the quiet runtime.** Every rule of the closure layer has the empty trace
(`ClosureRuntimeLayer.Call`, `trace_eq`), so a runtime that includes the closure calls has them at
its quiet runtime too (`ClosureRuntimeLayer.Call.transport` to the same trace type): the
allocation and the stores of the fixed arguments of a closure that the code of a closure builds,
which runs at the quiet runtime of the application layer. -/
theorem Runtime.ClosureRuntimeLayer.Includes.quiet {runtime : Runtime.Interface}
    (includes : ClosureRuntimeLayer.Includes runtime) :
    ClosureRuntimeLayer.Includes runtime.quiet where
  call call :=
    ⟨includes.call (ClosureRuntimeLayer.Call.transport (source := runtime.quiet)
      (target := runtime) rfl HEq.rfl call),
      by cases call <;> assumption⟩

/-- **The reference-count calls at the quiet runtime.** Every rule of the reference-count layer has
the empty trace (`RefCountRuntimeLayer.Call`), so a runtime that includes the reference-count
calls has them at its quiet runtime too: the increments and decrements in the code of a closure,
which runs at the quiet runtime of the application layer. -/
theorem Runtime.RefCountRuntimeLayer.Includes.quiet {runtime : Runtime.Interface}
    (includes : RefCountRuntimeLayer.Includes runtime) :
    RefCountRuntimeLayer.Includes runtime.quiet where
  call call := by
    cases call with
    | taggedInc odd => exact ⟨includes.call (.taggedInc odd), rfl⟩
    | taggedIncN odd => exact ⟨includes.call (.taggedIncN odd), rfl⟩
    | heapInc external_eq increment => exact ⟨includes.call (.heapInc external_eq increment), rfl⟩
    | heapIncN external_eq increment =>
      exact ⟨includes.call (.heapIncN external_eq increment), rfl⟩
    | decRefCold release => exact ⟨includes.call (.decRefCold release), rfl⟩
    | taggedDel odd => exact ⟨includes.call (.taggedDel odd), rfl⟩
    | heapDel free => exact ⟨includes.call (.heapDel free), rfl⟩
    | taggedDec odd => exact ⟨includes.call (.taggedDec odd), rfl⟩
    | heapDec external_eq release => exact ⟨includes.call (.heapDec external_eq release), rfl⟩
    | heapDecKnownShared count notOne release =>
      exact ⟨includes.call (.heapDecKnownShared count notOne release), rfl⟩
    | heapDecKnownExclusive count drops free =>
      exact ⟨includes.call (.heapDecKnownExclusive count drops free), rfl⟩

end CertiLean.CompCert.V318.Concrete

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- **A closure under construction, up to writes into other blocks.** `ClosureConstruction start
code arity numFixed values memory`: some memory that is the closure under construction from
`start` with the fixed arguments `values` (`ClosureInitialization`) agrees with `memory` at the
closure block `start.nextBlock`, which is valid in `memory`: the assignments of the frame between
the allocation and the stores write other blocks. -/
def ClosureConstruction (start : Memory.State) (code : Value) (arity numFixed : Nat)
    (values : List Value) (memory : Memory.State) : Prop :=
  ∃ model, ClosureInitialization start code arity numFixed values model ∧
    model.AgreesAt memory start.nextBlock ∧ memory.validBlock start.nextBlock

namespace ClosureConstruction

variable {start memory : Memory.State} {code : Value} {arity numFixed : Nat}
  {values : List Value}

/-- A closure under construction is one up to writes into other blocks. -/
theorem ofInitialization
    (initialization : ClosureInitialization start code arity numFixed values memory) :
    ClosureConstruction start code arity numFixed values memory :=
  ⟨memory, initialization, .refl memory start.nextBlock, initialization.validBlock⟩

/-- A Clight assignment (`Memory.assign`) to another block keeps the closure under construction
(`Memory.assignLocation_agreesAt_of_ne`, `Memory.nextBlock_assignLocation`). -/
theorem assignOther (construction : ClosureConstruction start code arity numFixed values memory)
    {composites : CompositeEnvironment} {type : Clight.CType} {assignedBlock : Block}
    {offset : Offset} {bitfield : Bitfield} {value : Value} {assigned : Memory.State}
    (different : start.nextBlock ≠ assignedBlock)
    (assignment : Memory.assign composites type memory assignedBlock offset bitfield value
      assigned) :
    ClosureConstruction start code arity numFixed values assigned := by
  obtain ⟨model, initialization, agrees, valid⟩ := construction
  refine ⟨model, initialization,
    agrees.trans (Memory.assignLocation_agreesAt_of_ne different assignment), ?_⟩
  delta Memory.State.validBlock
  rw [Memory.nextBlock_assignLocation assignment]
  exact valid

/-- The header word of the closure is `closureHeaderWord`. -/
theorem headerRead (construction : ClosureConstruction start code arity numFixed values memory) :
    memory.load .int32 start.nextBlock 4 = some (.int closureHeaderWord) := by
  obtain ⟨model, initialization, agrees, _⟩ := construction
  rw [← agrees.load]
  exact initialization.headerRead

/-- `m_num_fixed` of the closure holds the low 16 bits of `numFixed`. -/
theorem fixedCountRead
    (construction : ClosureConstruction start code arity numFixed values memory) :
    memory.load .int16Unsigned start.nextBlock 18 = some (halfwordValue numFixed) := by
  obtain ⟨model, initialization, agrees, _⟩ := construction
  rw [← agrees.load]
  exact initialization.fixedCountRead

/-- Every slot `index < numFixed` of the closure is writable. -/
theorem argumentWritable {index : Nat} (indexFits : index < numFixed)
    (construction : ClosureConstruction start code arity numFixed values memory) :
    memory.validAccess .int64 start.nextBlock (closureArgumentOffset index) .writable = true := by
  obtain ⟨model, initialization, agrees, _⟩ := construction
  rw [← agrees.validAccess]
  exact initialization.argumentWritable indexFits

/-- The store of `value` into the next slot `values.length < numFixed` appends `value`: the same
store into the agreeing closure under construction succeeds (`argumentWritable`) and appends
`value` (`ClosureInitialization.store`), and the two memories agree after it
(`Memory.State.AgreesAt.store`). -/
theorem store {value : Value} {stored : Memory.State} (indexFits : values.length < numFixed)
    (construction : ClosureConstruction start code arity numFixed values memory)
    (storeEquation : memory.store .int64 start.nextBlock (closureArgumentOffset values.length)
      value = some stored) :
    ClosureConstruction start code arity numFixed (values ++ [value]) stored := by
  obtain ⟨model, initialization, agrees, valid⟩ := construction
  obtain ⟨modelStored, modelStore⟩ : ∃ modelStored, model.store .int64 start.nextBlock
      (closureArgumentOffset values.length) value = some modelStored := by
    unfold Memory.State.store
    simp only [initialization.argumentWritable indexFits, ↓reduceIte]
    exact ⟨_, rfl⟩
  refine ⟨modelStored, initialization.store modelStore, agrees.store modelStore storeEquation, ?_⟩
  unfold Memory.State.validBlock
  rw [Memory.State.nextBlock_store storeEquation]
  exact valid

/-- **The closure under construction with all its fixed arguments stored is a closure object of
count 1** (`ClosureInitialization.closureObject`, `ClosureObject.ofAgreesAt`), when each value
reads back as itself after its 64-bit store (`decoded`). -/
theorem closureObject {functionBlock : Block} {functionOffset : Offset}
    (decoded : ∀ value ∈ values, Memory.decode .int64 (Memory.encode .int64 value) = value)
    (construction : ClosureConstruction start (.pointer functionBlock functionOffset) arity
      values.length values memory) :
    ClosureObject memory start.nextBlock 1 (.pointer functionBlock functionOffset) arity
      values := by
  obtain ⟨model, initialization, agrees, valid⟩ := construction
  exact (initialization.closureObject decoded).ofAgreesAt agrees valid

/-- A `.long` word reads back as itself after its 64-bit store
(`Memory.decode_encode_of_canonical`): the premise `decoded` of `closureObject` at tagged
scalar fixed arguments. -/
theorem decoded_of_tagged
    (tagged : ∀ value ∈ values, ∃ word : UInt64, value = .long word ∧ word % 2 = 1) :
    ∀ value ∈ values, Memory.decode .int64 (Memory.encode .int64 value) = value := by
  intro value member
  obtain ⟨word, rfl, _⟩ := tagged value member
  exact Memory.decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
    (value := .long word) rfl trivial

end ClosureConstruction

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime

/-- **The shared `lean_apply_1` on an owned closure with tagged scalar fixed arguments.** Let the
external calls of `runtime` contain the rules of `lean_apply_1` over `base` (`applies`: the
application layer `ClosureApplicationRuntimeLayer.extend program base` itself, or its quiet
runtime, at which the code of a closure that applies a closure runs). At a count above 1, the code
`code` of the closure of arity `values.length + 1 ≤ closureMaxArgs` with the fixed arguments
`values` (tagged scalar words), an internal function of the callee type that `Computes` `v` on
`values ++ [argument]` at the quiet base runtime, runs, and the release of the closure block stores
the count minus 1 (`ClosureObject.release`): the call returns `v` and keeps the closure object at
the count `count'`. -/
theorem CallsReturnOwned.applySharedFixedAt {program : CheckedProgram}
    {base runtime : Concrete.Runtime.Interface} {function calleeFunction : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {var : Clight.Ident → Clight.CType → Option Concrete.Value}
    {temps : TempEnvironment (clightModel program runtime)}
    {result : Option Clight.Ident} {identifier : Clight.Ident} {argumentTypes : List Clight.CType}
    {resultType : Clight.CType} {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement} {block : Concrete.Block} {count count' : UInt32}
    {code argument v w : Concrete.Value} {values : List Concrete.Value}
    (applies : ∀ {arguments : List Concrete.Value} {memory finalMemory : Memory.State}
      {result : Concrete.Value},
      Concrete.Runtime.ClosureApplicationRuntimeLayer.Call program base
          (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal
            LP64ClightContext.context)
          arguments memory base.emptyTrace result finalMemory →
        ∃ trace, runtime.externalCall
          (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal
            LP64ClightContext.context)
          arguments memory trace result finalMemory)
    (target : ExternalTarget program function identifier
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
        argumentTypes = some [.pointer block Concrete.Offset.zero, argument])
    (inside : owned block) (above : ¬ count.toInt32 ≤ 1)
    (next : (count.toInt32 - 1).toUInt32 = count')
    (withinMax : values.length + 1 ≤ RuntimeHeaderClight.closureMaxArgs)
    (tagged : ∀ value ∈ values, ∃ word : UInt64, value = .long word ∧ word % 2 = 1)
    (lookup : (clightModel program base).findFunction code = some (.internal calleeFunction))
    (calleeType : ClightSemantics.functionType calleeFunction =
      Concrete.Runtime.ClosureApplicationRuntimeLayer.calleeFunctionType (values.length + 1))
    (hcallee : Computes program base.quiet calleeFunction (values ++ [argument]) v)
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending
      (InvariantStates
        (fun memory => ClosureObject memory block count' code (values.length + 1) values) var
        (setOptionalTemp result v temps)) w) :
    CallsReturnOwned program runtime function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending
      (InvariantStates
        (fun memory => ClosureObject memory block count code (values.length + 1) values) var temps)
      w :=
  .external target (fun memory _ _ hS => by
    obtain ⟨object, rfl, rfl⟩ := hS
    obtain ⟨returnMemory, calleePreservation, calleeRun⟩ := hcallee memory
    obtain ⟨calleeTraces, calleeSteps⟩ := calleeRun .stop
    have quiet := Concrete.Steps.ofQuiet calleeSteps
    obtain ⟨exitMemory, release, releasePreservation, exitObject⟩ :=
      (object.preserved calleePreservation).release inside above next
    obtain ⟨trace, call⟩ := applies (.shared rfl rfl rfl withinMax object.countRead
      (fun same => above (by subst same; decide)) object.arityRead object.fixedCountRead
      object.functionRead object.argumentLoads
      (ClosureApplicationRuntimeLayer.FixedIncrements.scalars tagged) lookup calleeType quiet.1
      quiet.2 rfl release)
    exact ⟨_, hargs memory, trace, exitMemory, v,
      (calleePreservation.outside owned).trans releasePreservation, call, exitObject, rfl, rfl⟩)
    hrest

/-- **The exclusive `lean_apply_1` on an owned closure with fixed arguments.** Let the external
calls of `runtime` contain the rules of `lean_apply_1` over `base` (`applies`, as in
`applySharedFixedAt`). At the count 1, the code `code` of the closure of arity
`values.length + 1 ≤ closureMaxArgs` with the fixed arguments `values`, an internal function of
the callee type that `Computes` `v` on `values ++ [argument]` at the quiet base runtime, runs, and
the closure block is freed: the call returns `v`, from a memory of which nothing is kept. -/
theorem CallsReturnOwned.applyExclusiveFixedAt {program : CheckedProgram}
    {base runtime : Concrete.Runtime.Interface} {function calleeFunction : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {var : Clight.Ident → Clight.CType → Option Concrete.Value}
    {temps : TempEnvironment (clightModel program runtime)}
    {result : Option Clight.Ident} {identifier : Clight.Ident} {argumentTypes : List Clight.CType}
    {resultType : Clight.CType} {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement} {block : Concrete.Block}
    {code argument v w : Concrete.Value} {values : List Concrete.Value}
    (applies : ∀ {arguments : List Concrete.Value} {memory finalMemory : Memory.State}
      {result : Concrete.Value},
      Concrete.Runtime.ClosureApplicationRuntimeLayer.Call program base
          (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal
            LP64ClightContext.context)
          arguments memory base.emptyTrace result finalMemory →
        ∃ trace, runtime.externalCall
          (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal
            LP64ClightContext.context)
          arguments memory trace result finalMemory)
    (target : ExternalTarget program function identifier
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
        argumentTypes = some [.pointer block Concrete.Offset.zero, argument])
    (inside : owned block)
    (withinMax : values.length + 1 ≤ RuntimeHeaderClight.closureMaxArgs)
    (lookup : (clightModel program base).findFunction code = some (.internal calleeFunction))
    (calleeType : ClightSemantics.functionType calleeFunction =
      Concrete.Runtime.ClosureApplicationRuntimeLayer.calleeFunctionType (values.length + 1))
    (hcallee : Computes program base.quiet calleeFunction (values ++ [argument]) v)
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending
      (InvariantStates (fun _ => True) var (setOptionalTemp result v temps)) w) :
    CallsReturnOwned program runtime function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending
      (InvariantStates
        (fun memory => ClosureObject memory block 1 code (values.length + 1) values) var temps)
      w :=
  .external target (fun memory _ _ hS => by
    obtain ⟨object, rfl, rfl⟩ := hS
    obtain ⟨returnMemory, calleePreservation, calleeRun⟩ := hcallee memory
    obtain ⟨calleeTraces, calleeSteps⟩ := calleeRun .stop
    have quiet := Concrete.Steps.ofQuiet calleeSteps
    have returned := object.preserved calleePreservation
    have freeing := Memory.State.mallocFree_eq_clearRange
      (size := closureAllocationBytes values.length) returned.sizeWordRead
      (by simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]; omega)
      (by
        have fits : values.length + 1 ≤ 16 := withinMax
        simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]
        omega)
      returned.freeable
    obtain ⟨trace, call⟩ := applies (.exclusive rfl rfl rfl
      (ClosureObject.applyOneExclusiveCall (argument := argument) object withinMax) lookup
      calleeType quiet.1 quiet.2 rfl ⟨block, rfl, freeing⟩)
    exact ⟨_, hargs memory, trace, _, v,
      (calleePreservation.outside owned).mallocFree (.inr inside) freeing, call, trivial, rfl,
      rfl⟩) hrest

/-- The rules of `lean_apply_1` over `base` are calls of the application layer over `base`
(`ClosureApplicationRuntimeLayer.call_external`): the premise `applies` of `applySharedFixedAt`
and `applyExclusiveFixedAt` at `ClosureApplicationRuntimeLayer.extend program base`. -/
theorem applies_extend {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {arguments : List Concrete.Value} {memory finalMemory : Memory.State}
    {result : Concrete.Value}
    (call : Concrete.Runtime.ClosureApplicationRuntimeLayer.Call program base
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
      arguments memory base.emptyTrace result finalMemory) :
    ∃ trace, (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base).externalCall
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
      arguments memory trace result finalMemory :=
  ⟨_, Concrete.Runtime.ClosureApplicationRuntimeLayer.call_external call⟩

/-- The rules of `lean_apply_1` over `base` are calls of the quiet runtime of the application
layer over `base`: they have the empty trace (`ClosureApplicationRuntimeLayer.Call`,
`trace_eq`). The premise `applies` of `applySharedFixedAt` and `applyExclusiveFixedAt` inside the
code of a closure, which runs at that quiet runtime. -/
theorem applies_extend_quiet {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {arguments : List Concrete.Value} {memory finalMemory : Memory.State}
    {result : Concrete.Value}
    (call : Concrete.Runtime.ClosureApplicationRuntimeLayer.Call program base
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
      arguments memory base.emptyTrace result finalMemory) :
    ∃ trace,
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base).quiet.externalCall
        (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal
          LP64ClightContext.context)
        arguments memory trace result finalMemory :=
  ⟨_, Concrete.Runtime.ClosureApplicationRuntimeLayer.call_external call, rfl⟩


/-- **The memory after a call.** A memory after the call of a function that `Computes` from
`memory` (`Computes.callReturnsFrom`): the derivation of a body before its allocation follows one
memory, so that the closure block of the allocation is the frontier block of that memory. -/
noncomputable def Computes.calledMemory {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {callee : Clight.Function}
    {arguments : List (clightModel program runtime).Value} {v : (clightModel program runtime).Value}
    (h : Computes program runtime callee arguments v) (memory : Memory.State) : Memory.State :=
  (h.callReturnsFrom memory).choose

/-- The call returns `v` from `memory` into `h.calledMemory memory`, which preserves the existing
blocks. -/
theorem Computes.calledMemory_spec {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {callee : Clight.Function}
    {arguments : List (clightModel program runtime).Value} {v : (clightModel program runtime).Value}
    (h : Computes program runtime callee arguments v) (memory : Memory.State) :
    memory.PreservesExistingBlocks (h.calledMemory memory) ∧
      CallReturnsFrom program runtime callee arguments memory (h.calledMemory memory) v :=
  (h.callReturnsFrom memory).choose_spec

/-- The frontier only grows through a call (`PreservesExistingBlocks.frontierMonotone`). -/
theorem Computes.le_calledMemory {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {callee : Clight.Function}
    {arguments : List (clightModel program runtime).Value} {v : (clightModel program runtime).Value}
    (h : Computes program runtime callee arguments v) {memory : Memory.State} {n : Nat}
    (le : n ≤ memory.nextBlock.toNat) : n ≤ (h.calledMemory memory).nextBlock.toNat :=
  Nat.le_trans le (h.calledMemory_spec memory).1.frontierMonotone

/-- **The call of an internal function from one memory.** From the memory `start`, the call of
`callee` on arguments that have the values `vs` at every memory, which `Computes` `v`, leads to
the memory `hcallee.calledMemory start` with `v` in `result`. -/
theorem CallsReturnOwned.callFromAt {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function callee : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {start : Memory.State}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {temps : TempEnvironment (clightModel program runtime)} {result identifier : Clight.Ident}
    {args : List Clight.Expr} {pending : List Clight.Statement}
    {vs : List (clightModel program runtime).Value} {v w : (clightModel program runtime).Value}
    (target : CallTarget program function identifier callee)
    (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
      (callee.parameters.map Prod.snd) = some vs)
    (hcallee : Computes program runtime callee vs v)
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending
      (InvariantStates (· = hcallee.calledMemory start) var (temps.set result v)) w) :
    CallsReturnOwned program runtime function locals owned
      (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
      pending (InvariantStates (· = start) var temps) w :=
  .call target (fun memory _ _ hS => by
    obtain ⟨same, rfl, rfl⟩ := hS
    obtain ⟨preservation, run⟩ := hcallee.calledMemory_spec memory
    subst same
    exact ⟨vs, v, _, hargs _, preservation.outside owned, run, rfl, rfl, rfl⟩) hrest

/-- **The memory after an assignment to a local.** The memory after the Clight assignment of `v`
at the type `t` to the block of the local `x` (`Memory.assignLocation`), when it succeeds. -/
def assignedLocal (program : CheckedProgram) {runtime : Concrete.Runtime.Interface}
    (locals : LocalEnvironment (clightModel program runtime)) (x : Clight.Ident)
    (t : Clight.CType) (v : Concrete.Value) (memory : Memory.State) : Memory.State :=
  match locals x with
  | some (block, _) =>
    (Memory.assignLocation program.composites t memory block Concrete.Offset.zero .full v).getD
      memory
  | none => memory

/-- The premise `hkeep` of `InvariantStates.assign` from the memory `start`: the assignment of `v`
to `x` leads to the memory `assignedLocal program locals x t v start`. -/
theorem assignedLocal_keep {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {locals : LocalEnvironment (clightModel program runtime)} {start : Memory.State}
    {x : Clight.Ident} {t : Clight.CType} {v : (clightModel program runtime).Value} :
    ∀ memory block assigned, memory = start → locals x = some (block, t) →
      (clightModel program runtime).assign t memory block
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v
        assigned → assigned = assignedLocal program locals x t v start := by
  intro memory block assigned same lookup assignment
  subst same
  have equation : Memory.assignLocation program.composites t memory block Concrete.Offset.zero
      .full v = some assigned := assignment
  simp only [assignedLocal, lookup, equation]
  rfl

/-- An assignment keeps the frontier (`Memory.nextBlock_assignLocation`). -/
theorem nextBlock_assignedLocal {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {locals : LocalEnvironment (clightModel program runtime)} {x : Clight.Ident}
    {t : Clight.CType} {v : Concrete.Value} {memory : Memory.State} :
    (assignedLocal program locals x t v memory).nextBlock = memory.nextBlock := by
  unfold assignedLocal
  split
  · rename_i block _ _
    cases equation : Memory.assignLocation program.composites t memory block
      Concrete.Offset.zero .full v with
    | none => rfl
    | some assigned => exact Memory.nextBlock_assignLocation equation
  · rfl

/-- The frontier only grows through an assignment (`nextBlock_assignedLocal`). -/
theorem le_assignedLocal {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {locals : LocalEnvironment (clightModel program runtime)} {x : Clight.Ident}
    {t : Clight.CType} {v : Concrete.Value} {memory : Memory.State} {n : Nat}
    (le : n ≤ memory.nextBlock.toNat) :
    n ≤ (assignedLocal program locals x t v memory).nextBlock.toNat := by
  rw [nextBlock_assignedLocal]
  exact le

/-- **`lean_alloc_closure(code, arity, numFixed)` from the memory `start`**: the memory after it
is a closure under construction with no value on the fresh block `start.nextBlock`
(`ClosureConstruction.ofInitialization`), and the result is the pointer to that block. -/
theorem CallsReturnOwned.allocationFromAt {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {temps : TempEnvironment (clightModel program runtime)} {result : Option Clight.Ident}
    {identifier : Clight.Ident} {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement} {w : (clightModel program runtime).Value}
    {start : Memory.State} {code : Concrete.Value} {arity numFixed : Nat}
    (includes : ClosureRuntimeLayer.Includes runtime)
    (target : ExternalTarget program function identifier
      (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (arityPositive : 0 < arity) (numFixedFit : numFixed < arity) (arityFit : arity < UInt32.size)
    (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
      argumentTypes = some [code, constructorNaturalValue arity, constructorNaturalValue numFixed])
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending
      (InvariantStates (ClosureConstruction start code arity numFixed []) var
        (setOptionalTemp result (.pointer start.nextBlock Concrete.Offset.zero) temps)) w) :
    CallsReturnOwned program runtime function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending (InvariantStates (· = start) var temps) w :=
  .allocation includes target arityPositive numFixedFit arityFit (fun memory _ _ hS => by
    obtain ⟨rfl, rfl, rfl⟩ := hS
    exact ⟨_, hargs memory, fun _ initialization =>
      ⟨.ofInitialization initialization, rfl, rfl⟩⟩) hrest

/-- The premise `hkeep` of `InvariantStates.assign` at a closure under construction, when no local
of the frame is the closure block (`distinct`, `ClosureConstruction.assignOther`). -/
theorem closureConstruction_keepAssign {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {locals : LocalEnvironment (clightModel program runtime)} {start : Memory.State}
    {code : Concrete.Value} {arity numFixed : Nat} {values : List Concrete.Value}
    {x : Clight.Ident} {t : Clight.CType} {v : (clightModel program runtime).Value}
    (distinct : ∀ {y : Clight.Ident} {b : Concrete.Block} {s : Clight.CType},
      locals y = some (b, s) → b ≠ start.nextBlock) :
    ∀ memory b assigned, ClosureConstruction start code arity numFixed values memory →
      locals x = some (b, t) →
      (clightModel program runtime).assign t memory b
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v
        assigned → ClosureConstruction start code arity numFixed values assigned :=
  fun _ _ _ construction lookup assignment =>
    construction.assignOther (composites := program.composites)
      (fun same => distinct lookup same.symm) assignment

/-- **`lean_closure_set` on an owned closure under construction**: the store of `argument` into the
next slot `values.length < numFixed` appends it (`ClosureConstruction.store`, through
`CallsReturnOwned.setter`). -/
theorem CallsReturnOwned.closureSetAt {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {temps : TempEnvironment (clightModel program runtime)} {result : Option Clight.Ident}
    {identifier : Clight.Ident} {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement} {w : (clightModel program runtime).Value}
    {start : Memory.State} {code argument : Concrete.Value} {arity numFixed : Nat}
    {values : List Concrete.Value}
    (includes : ClosureRuntimeLayer.Includes runtime)
    (target : ExternalTarget program function identifier
      (ClosureRuntimeLayer.setterExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (indexFit : values.length < numFixed) (numFixedFit : numFixed < 2 ^ 16)
    (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
      argumentTypes = some [.pointer start.nextBlock Concrete.Offset.zero,
        constructorNaturalValue values.length, argument])
    (inside : owned start.nextBlock)
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending
      (InvariantStates (ClosureConstruction start code arity numFixed (values ++ [argument])) var
        (setOptionalTemp result .undefined temps)) w) :
    CallsReturnOwned program runtime function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending (InvariantStates (ClosureConstruction start code arity numFixed values) var temps)
      w :=
  CallsReturnOwned.setter includes target indexFit numFixedFit (fun memory _ _ hS => by
    obtain ⟨construction, rfl, rfl⟩ := hS
    exact ⟨start.nextBlock, closureHeaderWord, argument, hargs memory, inside,
      construction.headerRead, extractBitfield_closureHeaderWord, construction.fixedCountRead,
      construction.argumentWritable indexFit,
      fun stored storeEquation => ⟨construction.store indexFit storeEquation, rfl, rfl⟩⟩) hrest

/-- **The closure object once every fixed argument is stored.** A derivation from the closure
object of count 1 with the tagged scalar fixed arguments `values` is one from the closure under
construction with `values.length` fixed arguments, all stored
(`ClosureConstruction.closureObject`, `decoded_of_tagged`). -/
theorem CallsReturnOwned.ofClosureConstruction {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {statement : Clight.Statement} {pending : List Clight.Statement}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {temps : TempEnvironment (clightModel program runtime)}
    {w : (clightModel program runtime).Value} {start : Memory.State}
    {functionBlock : Concrete.Block} {functionOffset : Concrete.Offset} {arity : Nat}
    {values : List Concrete.Value}
    (tagged : ∀ value ∈ values, ∃ word : UInt64, value = .long word ∧ word % 2 = 1)
    (h : CallsReturnOwned program runtime function locals owned statement pending
      (InvariantStates (fun memory => ClosureObject memory start.nextBlock 1
        (.pointer functionBlock functionOffset) arity values) var temps) w) :
    CallsReturnOwned program runtime function locals owned statement pending
      (InvariantStates (ClosureConstruction start (.pointer functionBlock functionOffset) arity
        values.length values) var temps) w :=
  h.weaken fun _ _ _ hS =>
    ⟨hS.1.closureObject (ClosureConstruction.decoded_of_tagged tagged), hS.2⟩

/-- No fixed argument is tagged. -/
theorem tagged_nil :
    ∀ value ∈ ([] : List Concrete.Value), ∃ word : UInt64, value = .long word ∧ word % 2 = 1 :=
  fun _ member => nomatch member

/-- An odd `.long` word in front of tagged fixed arguments. -/
theorem tagged_cons {word : UInt64} {values : List Concrete.Value} (odd : word % 2 = 1)
    (rest : ∀ value ∈ values, ∃ word : UInt64, value = .long word ∧ word % 2 = 1) :
    ∀ value ∈ (.long word :: values), ∃ word : UInt64, value = .long word ∧ word % 2 = 1 := by
  intro value member
  cases member with
  | head => exact ⟨word, rfl, odd⟩
  | tail _ member => exact rest value member

/-- **The shared `lean_apply_1` on an owned closure of arity 1 with no fixed argument.** At a
count above 1, the code `code` of the closure, an internal function of the callee type that
`Computes` `v` on `[argument]` at the quiet base runtime, runs, and the release of the closure
block stores the count minus 1 (`ClosureObject.release`): the call returns `v` and keeps the
closure object at the count `count'`: `applySharedFixedAt` at no fixed argument over the
application layer (`applies_extend`). -/
theorem CallsReturnOwned.applySharedAt {program : CheckedProgram}
    {base : Concrete.Runtime.Interface} {function calleeFunction : Clight.Function}
    {locals : LocalEnvironment
      (clightModel program (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base))}
    {owned : Concrete.Block → Prop}
    {var : Clight.Ident → Clight.CType → Option Concrete.Value}
    {temps : TempEnvironment
      (clightModel program (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base))}
    {result : Option Clight.Ident} {identifier : Clight.Ident} {argumentTypes : List Clight.CType}
    {resultType : Clight.CType} {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement} {block : Concrete.Block} {count count' : UInt32}
    {code argument v w : Concrete.Value}
    (target : ExternalTarget program function identifier
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (hargs : ∀ memory, evalArgs? (clightModel program
        (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base))
        var temps memory args argumentTypes = some [.pointer block Concrete.Offset.zero, argument])
    (inside : owned block) (above : ¬ count.toInt32 ≤ 1)
    (next : (count.toInt32 - 1).toUInt32 = count')
    (lookup : (clightModel program base).findFunction code = some (.internal calleeFunction))
    (calleeType : ClightSemantics.functionType calleeFunction =
      Concrete.Runtime.ClosureApplicationRuntimeLayer.calleeFunctionType 1)
    (hcallee : Computes program base.quiet calleeFunction [argument] v)
    (hrest : CallsReturnOwned program
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base) function locals owned
      .skip pending
      (InvariantStates (fun memory => ClosureObject memory block count' code 1 []) var
        (setOptionalTemp result v temps)) w) :
    CallsReturnOwned program (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base)
      function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending (InvariantStates (fun memory => ClosureObject memory block count code 1 []) var temps)
      w :=
  applySharedFixedAt (values := []) applies_extend target hargs inside above next (by decide)
    tagged_nil lookup calleeType hcallee hrest

/-- **The exclusive `lean_apply_1` on an owned closure of arity 1 with no fixed argument.** At
the count 1, the code `code` of the closure, an internal function of the callee type that
`Computes` `v` on `[argument]` at the quiet base runtime, runs, and the closure block is freed:
the call returns `v`, from a memory of which nothing is kept: `applyExclusiveFixedAt` at no fixed
argument over the application layer (`applies_extend`). -/
theorem CallsReturnOwned.applyExclusiveAt {program : CheckedProgram}
    {base : Concrete.Runtime.Interface} {function calleeFunction : Clight.Function}
    {locals : LocalEnvironment
      (clightModel program (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base))}
    {owned : Concrete.Block → Prop}
    {var : Clight.Ident → Clight.CType → Option Concrete.Value}
    {temps : TempEnvironment
      (clightModel program (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base))}
    {result : Option Clight.Ident} {identifier : Clight.Ident} {argumentTypes : List Clight.CType}
    {resultType : Clight.CType} {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement} {block : Concrete.Block}
    {code argument v w : Concrete.Value}
    (target : ExternalTarget program function identifier
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (hargs : ∀ memory, evalArgs? (clightModel program
        (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base))
        var temps memory args argumentTypes = some [.pointer block Concrete.Offset.zero, argument])
    (inside : owned block)
    (lookup : (clightModel program base).findFunction code = some (.internal calleeFunction))
    (calleeType : ClightSemantics.functionType calleeFunction =
      Concrete.Runtime.ClosureApplicationRuntimeLayer.calleeFunctionType 1)
    (hcallee : Computes program base.quiet calleeFunction [argument] v)
    (hrest : CallsReturnOwned program
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base) function locals owned
      .skip pending (InvariantStates (fun _ => True) var (setOptionalTemp result v temps)) w) :
    CallsReturnOwned program (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base)
      function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending (InvariantStates (fun memory => ClosureObject memory block 1 code 1 []) var temps)
      w :=
  applyExclusiveFixedAt (values := []) applies_extend target hargs inside (by decide) lookup
    calleeType hcallee hrest

/-- NON-VACUITY of the premise `tagged` of `applySharedFixedAt` and `ofClosureConstruction`: the
boxed `true`, the word `lean_box(1) = 3`, is one tagged fixed argument. -/
example : ∀ value ∈ [Concrete.Value.long (UInt64.ofNat (2 * 1 + 1))],
    ∃ word : UInt64, value = .long word ∧ word % 2 = 1 :=
  tagged_cons (by decide) tagged_nil

/-- NON-VACUITY of the premises `withinMax`, `indexFit`, `numFixedFit` and `numFixedFit` of the
closure of goal shape `fun b => decide (∀ c, p b c)`: the code of arity 2 with one fixed
argument. -/
example : [Concrete.Value.long 3].length + 1 ≤ RuntimeHeaderClight.closureMaxArgs ∧
    ([] : List Concrete.Value).length < 1 ∧ (1 : Nat) < 2 ^ 16 ∧ (1 : Nat) < 2 := by
  decide

/-- NON-VACUITY of `ClosureConstruction`: every closure under construction with at most
`numFixed` values exists (`ClosureInitialization.exists_of_length_le`), and is one up to writes
into other blocks. -/
example (start : Memory.State) (code : Concrete.Value) :
    ∃ memory, ClosureConstruction start code 2 1 [.long 3] memory := by
  obtain ⟨memory, initialization⟩ :=
    ClosureInitialization.exists_of_length_le start code 2 1 [.long 3] (by decide)
  exact ⟨memory, .ofInitialization initialization⟩

end CertiLean.Runtime.Header.Inline
