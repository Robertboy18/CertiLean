/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Concrete.ClosureApply
public import CertiLean.Runtime.Header.Inline.Concrete
public import CertiLean.Simulation.Concrete.Call.Module
public import CertiLean.Simulation.Concrete.Closure.Counts
public import CertiLean.Simulation.Header.Inline.CallSiteSteps
public import CertiLean.Source.ClosureApplication.Shared

/-!
# The closure block of a source closure application and the call of `lean_apply_n`

An exclusive saturating application of a source closure (`exclusiveApplyClosure`) names the heap
object of the closure, its code, its fixed arguments and the call of its code. When the closure
objects of the source heap are related to their blocks (`EmbeddedClosureHeapRelation`) and the C
values of the closure and of the applied arguments are related to the source ones, the C call of
`lean_apply_n` at `n = arguments.length` on them reaches the exclusive saturating call of the
code pointer of the closure (`ApplyExclusiveCall`):

* `decode_exclusiveApplyClosure`: the closure value is the pointer to the block of the closure
  object, `lean_apply_n` loads the code pointer and C values related to the fixed arguments, and
  the callee arguments, those values followed by the applied ones, are related to the source
  arguments of the call of the code.
* `decode_sharedApplyClosure`: the same for a shared saturating application
  (`sharedApplyClosure`): the closure block gives every premise of the rule `shared` of
  `ClosureApplicationRuntimeLayer.Call` that reads memory before the increments, a count word
  other than 1 among them, and the loaded fixed arguments are related to the source ones.

Both hold for every closure, every arity and every `n`. With a counted run of the callee they give
the whole C call of `lean_apply_n`:

* `CountedStoppedCallRun`: the counted run of a callee as `lean_apply_n` makes it (continuation
  `stop`, empty traces), keeping the allocation relation, `CountsReady` and the closure blocks
  (`EmbeddedClosureHeapRelation`); `CalleesRun`: every source call of `call` is one, at headroom 0,
  of the internal function its code pointer finds, with the callee type of `lean_apply_n`.
* `CountedStoppedCallRun.of_computes`: in a runtime whose external calls have the empty trace, a
  callee that computes (`Computes`) a related result from the calling state back to it is one;
  `CalleesRun.of_computes`: so `CalleesRun` holds when every call keeps the state and its callee,
  found at the code map, has the callee type of `lean_apply_n` and computes a related result.
* `exists_sharedCallWith` and `exists_exclusiveCallWith`: under `CalleesRunWith` (below), a shared
  saturating application whose closure stays allocated at the release, and every exclusive one, are
  the external call of `lean_apply_n` in
  `ClosureApplicationRuntimeLayer.extend program base` (the rules `shared` and `exclusive` of
  `ClosureApplicationRuntimeLayer.Call`), keeping the allocation relation, `CountsReady 0` and the
  closure blocks, with a related result.
* `countedApplicationsRefine`: hence `CountedApplicationsRefine` at headroom 0 for those
  applications (`MatchedApplyClosure call`), for every program and every
  call relation whose calls run (`CalleesRun`) and keep the caller's locals.
* `CountedApplicationsRefineWith`: the same contract with further premises `extra`, which hold
  before the call and after it; `CountedApplicationsRefine` is its case at `extra := []`.
* `CountedStoppedCallRunWith` and `CalleesRunWith`: the callee runs with further premises `extra`
  in the same way (`CountedStoppedCallRun` and `CalleesRun` are their cases at `extra := []`);
  `CountedStoppedCallRunWith.of_computes` and `CalleesRunWith.of_computes`: a computing callee
  keeps every member of `extra` that survives target-only activity preserving every existing
  block; `exists_sharedCallWith`, `exists_exclusiveCallWith` and `countedApplicationsRefineWith`:
  the external call of `lean_apply_n` and the contract at `extra` under `CalleesRunWith`, for every
  `extra` whose members survive the increments of the fixed arguments, the non-final release and
  the free of the closure (`KeepsIncrementZero`, `KeepsDecrement`, `KeepsRelease`).
  `CalleesRun.of_computes` and `countedApplicationsRefine` are the cases at `extra := []`.

Every result holds for every program, every closure, every arity and every `n`. Compiler IR → C refinement.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- Related argument lists have the same length. -/
private theorem argumentsRelation_length {allocation : BlockAllocation}
    {sources : List SourceValue} {targets : List Value}
    (related : allocation.ArgumentsRelation sources targets) :
    targets.length = sources.length := by
  induction related with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

/-- Lists of the same length related at every position are related. -/
private theorem argumentsRelation_of_getElem? {allocation : BlockAllocation} :
    ∀ {sources : List SourceValue} {targets : List Value}, targets.length = sources.length →
      (∀ (index : Nat) sourceValue targetValue, sources[index]? = some sourceValue →
        targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue) →
      allocation.ArgumentsRelation sources targets
  | [], [], _, _ => .nil
  | source :: sources, target :: targets, length, related =>
      .cons (related 0 source target rfl rfl)
        (argumentsRelation_of_getElem? (by simpa using length) fun index =>
          related (index + 1))

/-- Related argument lists stay related after related ones are appended. -/
private theorem argumentsRelation_append {allocation : BlockAllocation}
    {sources sources' : List SourceValue} {targets targets' : List Value}
    (related : allocation.ArgumentsRelation sources targets)
    (related' : allocation.ArgumentsRelation sources' targets') :
    allocation.ArgumentsRelation (sources ++ sources') (targets ++ targets') := by
  induction related with
  | nil => exact related'
  | cons head _ ih => exact .cons head ih

/-- A closure object of a well-formed state has the closure tag. -/
private theorem closureTag_of_wellFormed {limits : CertiLean.RuntimeLimits}
    {state : CertiLean.Runtime.State} (wellFormed : state.WellFormed limits)
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject} {function : Name}
    {arity : Nat} {fixedArgs : List SourceValue} (lookup : state.heap address = some object)
    (payload : object.payload = .closure function arity fixedArgs) :
    object.header.tag = CertiLean.Runtime.SpecialTag.closure.encode := by
  have valid := (wellFormed.validObjects address object lookup).2
  rw [payload] at valid
  exact valid.1

/-- **The closure block of an exclusive application (compiler IR → C refinement).** Let
`exclusiveApplyClosure call closure arguments state state' result` hold in a well-formed `state`,
the closure objects of
`state.heap` be related to their blocks in `memory` with the code map `code`, and the C values
`closureValue :: argumentValues` be related to `closure :: arguments` in `allocation`. Then the
closure is the heap address `address` of an object of `function` with the fixed arguments
`fixedArgs`; `closureValue` is the pointer to its block; `lean_apply_n` on `closureValue` and
`argumentValues` reaches the exclusive saturating call of `code function` on `targets ++
argumentValues` (`ApplyExclusiveCall`), where `targets ++ argumentValues` is related to
`fixedArgs ++ arguments`; and `call function (fixedArgs ++ arguments)` goes from `state` with the
closure object erased to `state'` with `result`. -/
theorem decode_exclusiveApplyClosure
    {call : Name → List SourceValue → CertiLean.Runtime.State → CertiLean.Runtime.State →
      SourceValue → Prop}
    {closure : SourceValue} {arguments : List SourceValue}
    {state state' : CertiLean.Runtime.State} {result : SourceValue}
    {allocation : BlockAllocation} {code : Name → Value} {memory : Memory.State}
    {closureValue : Value} {argumentValues : List Value}
    (applied :
      CertiLean.Runtime.exclusiveApplyClosure call closure arguments state state' result)
    {limits : CertiLean.RuntimeLimits} (wellFormed : state.WellFormed limits)
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (related :
      allocation.ArgumentsRelation (closure :: arguments) (closureValue :: argumentValues)) :
    ∃ address function fixedArgs targets,
      closureValue = .pointer (allocation.embedding address) Offset.zero ∧
        ApplyExclusiveCall memory closureValue argumentValues (code function)
          (targets ++ argumentValues) fixedArgs.length ∧
        allocation.ArgumentsRelation (fixedArgs ++ arguments) (targets ++ argumentValues) ∧
        call function (fixedArgs ++ arguments) (state.eraseObject address) state' result := by
  obtain ⟨address, object, function, fixedArgs, rfl, lookup, exclusive, payload, positive, bound,
    run⟩ := applied
  cases related with
  | cons closureRelated argumentsRelated =>
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp closureRelated
    have length := argumentsRelation_length argumentsRelated
    have block := closures address object function _ fixedArgs lookup payload
    rw [← length] at block
    obtain ⟨targets, applyCall, targetsLength, targetsRelated⟩ :=
      block.exists_applyExclusiveCall argumentValues exclusive
        (closureTag_of_wellFormed wellFormed lookup payload) (by rw [length]; exact positive)
        (by rw [length]; exact bound)
    exact ⟨address, function, fixedArgs, targets, rfl, applyCall,
      argumentsRelation_append (argumentsRelation_of_getElem? targetsLength targetsRelated)
        argumentsRelated, run⟩

/-- The count word of an object whose count is not the single-threaded count 1 is not 1. -/
private theorem countWord_ne_one {references : CertiLean.Runtime.RefCount} {rc : Int32}
    (encodes : references.Encodes rc) (notOne : references ≠ .singleThreaded 1) :
    rc.toUInt32 ≠ 1 := by
  intro word
  have rc_eq : rc = 1 := by
    rw [← Int32.toInt32_toUInt32 rc, word]
    rfl
  subst rc_eq
  have one : (1 : Int32).toInt = 1 := by decide
  cases references with
  | uncounted => exact absurd (show (1 : Int32) = 0 from encodes) (by decide)
  | singleThreaded count =>
      obtain ⟨_, value⟩ := encodes
      exact notOne (by congr 1; omega)
  | multiThreaded count =>
      obtain ⟨_, _, value⟩ := encodes
      omega
  | stuck =>
      exact absurd (show CertiLean.Runtime.RcModel.isDropStopped 1 = true from encodes)
        (by decide)

/-- **The closure block of a shared application (compiler IR → C refinement).** Let
`sharedApplyClosure call closure arguments state state' result` hold, the closure objects of
`state.heap` be related to their blocks in `memory` with the code map `code`, and the C values
`closureValue :: argumentValues` be related to `closure :: arguments` in `allocation`. Then the
closure is the heap address `address` of an object of `function` with the fixed arguments
`fixedArgs`; `closureValue` is the pointer to its block, whose count word `count` is not 1, whose
`m_arity` is `fixedArgs.length + argumentValues.length` (at most `closureMaxArgs`, with
`argumentValues` nonempty), whose `m_num_fixed` is `fixedArgs.length`, whose `m_fun` is
`code function`, and whose `m_objs` load as `fixed`, related to `fixedArgs`; the source increments
`fixedArgs` from `state` to `incremented`, decrements the closure from there to `released`, and
calls `function` on `fixedArgs ++ arguments` from `released` to `state'` with `result`. -/
theorem decode_sharedApplyClosure
    {call : Name → List SourceValue → CertiLean.Runtime.State → CertiLean.Runtime.State →
      SourceValue → Prop}
    {closure : SourceValue} {arguments : List SourceValue}
    {state state' : CertiLean.Runtime.State} {result : SourceValue}
    {allocation : BlockAllocation} {code : Name → Value} {memory : Memory.State}
    {closureValue : Value} {argumentValues : List Value}
    (applied :
      CertiLean.Runtime.sharedApplyClosure call closure arguments state state' result)
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (related :
      allocation.ArgumentsRelation (closure :: arguments) (closureValue :: argumentValues)) :
    ∃ address function fixedArgs incremented released fixed count,
      closureValue = .pointer (allocation.embedding address) Offset.zero ∧
        memory.load .int32 (allocation.embedding address) 0 = some (.int count) ∧ count ≠ 1 ∧
        0 < argumentValues.length ∧
        fixedArgs.length + argumentValues.length ≤ RuntimeHeaderClight.closureMaxArgs ∧
        memory.load .int16Unsigned (allocation.embedding address) 16 =
          some (halfwordValue (fixedArgs.length + argumentValues.length)) ∧
        memory.load .int16Unsigned (allocation.embedding address) 18 =
          some (halfwordValue fixedArgs.length) ∧
        memory.load .int64 (allocation.embedding address) 8 = some (code function) ∧
        closureArgumentLoads memory (allocation.embedding address) 0 fixedArgs.length =
          some fixed ∧
        allocation.ArgumentsRelation fixedArgs fixed ∧
        CertiLean.Runtime.Increments fixedArgs state incremented ∧
        CertiLean.Runtime.ReferenceDecrement (.heap address) 1 false false none incremented
          released ∧
        call function (fixedArgs ++ arguments) released state' result := by
  obtain ⟨address, object, function, fixedArgs, incremented, released, rfl, lookup, notOne,
    payload, positive, bound, increments, release, run⟩ :=
    CertiLean.Runtime.sharedApplyClosure_iff_referenceDecrement.mp applied
  cases related with
  | cons closureRelated argumentsRelated =>
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp closureRelated
    have length := argumentsRelation_length argumentsRelated
    have block := closures address object function _ fixedArgs lookup payload
    rw [← length] at block
    obtain ⟨fixed, loads, fixedLength, fixedRelated⟩ :=
      block.exists_closureArgumentLoads fixedArgs.length 0 (by omega)
    obtain ⟨rc, rcRead, encodes⟩ := block.rcRead
    exact ⟨address, function, fixedArgs, incremented, released, fixed, rc.toUInt32, rfl,
      rcRead, countWord_ne_one encodes notOne, by rw [length]; exact positive,
      by rw [length]; exact bound, block.arityRead, block.fixedCountRead, block.functionRead,
      loads,
      argumentsRelation_of_getElem? fixedLength fun index sourceValue targetValue sourceLookup =>
        fixedRelated index sourceValue targetValue (by simpa using sourceLookup),
      increments, release, run⟩

/--
`CountedStoppedCallRunWith program base projectionIds code function headroom extra arguments state
finalState result`: the counted run of the callee `function` of a closure as `lean_apply_n` makes
it, in `clightModel program base`, at the further premises `extra` (on a world, a source state and
a target memory). From every world related to `state` by `AllocationStateRelation`, with
`CountsReady headroom`, the closure blocks related by `code` (`EmbeddedClosureHeapRelation`), every
member of `extra`, valid `reserved` blocks and C values related to `arguments`, the call of
`function` with the continuation `stop` returns, with only empty traces, a value related to
`result` in a world extending the first one, in a memory that keeps the contents and permissions
of the `reserved` blocks, related to `finalState` in the same four ways.
-/
def CountedStoppedCallRunWith (program : CheckedProgram) (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Lean.Name → Value)
    (function : Clight.Function) (headroom : Nat)
    (extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop))
    (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value),
    AllocationStateRelation projectionIds reserved allocation state memory →
    CountsReady headroom allocation state memory →
    EmbeddedClosureHeapRelation allocation.embedding code state.heap memory →
    (∀ premise ∈ extra, premise allocation state memory) →
    (∀ block, reserved block → memory.validBlock block) →
    allocation.ArgumentsRelation arguments argumentValues →
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program base)
          (ClightSemantics.FunctionEntry1 (clightModel program base) (allocator program base))
          (.calling (.internal function) argumentValues .stop memory) traces
          (.returning resultValue .stop finalMemory) ∧
        (∀ trace ∈ traces, trace = base.emptyTrace) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
        CountsReady headroom finalAllocation finalState finalMemory ∧
        EmbeddedClosureHeapRelation finalAllocation.embedding code finalState.heap finalMemory ∧
        (∀ premise ∈ extra, premise finalAllocation finalState finalMemory) ∧
        finalAllocation.ValueRelation result resultValue

/--
`CountedStoppedCallRun program base projectionIds code function headroom arguments state finalState
result` is `CountedStoppedCallRunWith … headroom [] arguments state finalState result`: the counted
run of the callee `function` without further premises.
-/
def CountedStoppedCallRun (program : CheckedProgram) (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Lean.Name → Value)
    (function : Clight.Function) (headroom : Nat) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  CountedStoppedCallRunWith program base projectionIds code function headroom [] arguments state
    finalState result

/-- `CalleesRunWith program base projectionIds code call extra`: every source call `call name
arguments state finalState result` is the counted run at headroom 0 and at the further premises
`extra` (`CountedStoppedCallRunWith`) of the internal function that `code name` points to, whose
type is the callee type of `lean_apply_n` at `arguments.length`
(`ClosureApplicationRuntimeLayer.calleeFunctionType`). -/
def CalleesRunWith (program : CheckedProgram) (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Lean.Name → Value)
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)) : Prop :=
  ∀ name arguments state finalState result, call name arguments state finalState result →
    ∃ function,
      (clightModel program base).findFunction (code name) = some (.internal function) ∧
        ClightSemantics.functionType function =
          ClosureApplicationRuntimeLayer.calleeFunctionType arguments.length ∧
        CountedStoppedCallRunWith program base projectionIds code function 0 extra arguments
          state finalState result

/-- `CalleesRun program base projectionIds code call` is `CalleesRunWith program base
projectionIds code call []`: the callee runs without further premises. -/
def CalleesRun (program : CheckedProgram) (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Lean.Name → Value)
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  CalleesRunWith program base projectionIds code call []

/-- **A computing callee is a counted stopped run at further premises.** As
`CountedStoppedCallRun.of_computes`, a `CountedStoppedCallRunWith` at every further premises
`extra` whose members survive target-only activity that preserves every existing block
(`preserves`): the call returns in such a memory. -/
theorem CountedStoppedCallRunWith.of_computes {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {code : Lean.Name → Value}
    {function : Clight.Function} {headroom : Nat} {arguments : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (quiet : ∀ external values memory trace returned memory',
      (clightModel program base).externalCall external values memory trace returned memory' →
        trace = (clightModel program base).emptyTrace)
    (computes :
      ∀ (allocation : BlockAllocation) (argumentValues : List Value),
        allocation.ArgumentsRelation arguments argumentValues →
          ∃ v, CertiLean.Runtime.Header.Inline.Computes program base function argumentValues v ∧
            ∀ laterAllocation : BlockAllocation, laterAllocation.ValueRelation result v)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise) :
    CountedStoppedCallRunWith program base projectionIds code function headroom extra arguments
      state state result := by
  intro reserved allocation memory argumentValues relation counts closures held reservedValid
    related
  obtain ⟨v, run, valueRelated⟩ := computes allocation argumentValues related
  obtain ⟨finalMemory, preservation, steps⟩ := run memory
  obtain ⟨traces, steps⟩ := steps .stop
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ := relation.preserveTarget preservation
  exact ⟨v, finalMemory, laterAllocation, traces, steps, steps.traces_empty_of_quiet quiet,
    extension, preservation.preservesReservedBlocks reservedValid, laterRelation,
    counts.preserveTarget relation extension preservation,
    EmbeddedClosureHeapRelation.keepsPreserveTarget code relation extension preservation closures,
    fun premise member => preserves premise member relation extension preservation
      (held premise member),
    valueRelated laterAllocation⟩

/-- **A computing callee is a counted stopped run.** In a runtime whose external calls all have the
empty trace (`quiet`), a source call from `state` back to `state` with result `result`, such that
C values related to `arguments` (in any world) make `function` compute (`Computes`) a value
related to `result` in every world, is a `CountedStoppedCallRun` of `function` at every headroom
and every code map: the call returns in a memory that preserves every block of the calling memory,
so `AllocationStateRelation`, `CountsReady headroom` and the closure blocks hold again after the
return (`AllocationStateRelation.preserveTarget`, `CountsReady.preserveTarget`,
`EmbeddedClosureHeapRelation.keepsPreserveTarget`). -/
theorem CountedStoppedCallRun.of_computes {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {code : Lean.Name → Value}
    {function : Clight.Function} {headroom : Nat} {arguments : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (quiet : ∀ external values memory trace returned memory',
      (clightModel program base).externalCall external values memory trace returned memory' →
        trace = (clightModel program base).emptyTrace)
    (computes :
      ∀ (allocation : BlockAllocation) (argumentValues : List Value),
        allocation.ArgumentsRelation arguments argumentValues →
          ∃ v, CertiLean.Runtime.Header.Inline.Computes program base function argumentValues v ∧
            ∀ laterAllocation : BlockAllocation, laterAllocation.ValueRelation result v) :
    CountedStoppedCallRun program base projectionIds code function headroom arguments state state
      result :=
  CountedStoppedCallRunWith.of_computes quiet computes (fun _ member => nomatch member)

/-- **Callees that compute run as counted calls at further premises.** As
`CalleesRun.of_computes`, `CalleesRunWith` at every further premises `extra` whose members survive
target-only activity that preserves every existing block (`preserves`). -/
theorem CalleesRunWith.of_computes {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {code : Lean.Name → Value}
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (quiet : ∀ external values memory trace returned memory',
      (clightModel program base).externalCall external values memory trace returned memory' →
        trace = (clightModel program base).emptyTrace)
    (computes :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          finalState = state ∧
            ∃ function,
              (clightModel program base).findFunction (code name) = some (.internal function) ∧
                ClightSemantics.functionType function =
                  ClosureApplicationRuntimeLayer.calleeFunctionType arguments.length ∧
                ∀ (allocation : BlockAllocation) (argumentValues : List Value),
                  allocation.ArgumentsRelation arguments argumentValues →
                    ∃ v, CertiLean.Runtime.Header.Inline.Computes program base function
                        argumentValues v ∧
                      ∀ laterAllocation : BlockAllocation, laterAllocation.ValueRelation result v)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise) :
    CalleesRunWith program base projectionIds code call extra := by
  intro name arguments state finalState result called
  obtain ⟨rfl, function, find, type, run⟩ := computes name arguments state finalState result called
  exact ⟨function, find, type, CountedStoppedCallRunWith.of_computes quiet run preserves⟩

/-- **Callees that compute run as counted calls.** For every program `program`, base runtime
`base` whose external calls have the empty trace (`quiet`), projection identifiers, code map `code`
and call relation `call`: when every call of `call` from `state` keeps `state`, and its callee is a
function that `clightModel program base` finds at `code name`, of the callee type of `lean_apply_n`
at the number of arguments, that computes (`Computes`), on every C arguments related to the source
arguments in a world, a value related to the source result in every world, then
`CalleesRun program base projectionIds code call` (`CountedStoppedCallRun.of_computes` at headroom
0). At a runtime whose traces are `Unit`, as the dispatcher's, `quiet` is
`fun _ _ _ _ _ _ _ => rfl`. -/
theorem CalleesRun.of_computes {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {code : Lean.Name → Value}
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (quiet : ∀ external values memory trace returned memory',
      (clightModel program base).externalCall external values memory trace returned memory' →
        trace = (clightModel program base).emptyTrace)
    (computes :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          finalState = state ∧
            ∃ function,
              (clightModel program base).findFunction (code name) = some (.internal function) ∧
                ClightSemantics.functionType function =
                  ClosureApplicationRuntimeLayer.calleeFunctionType arguments.length ∧
                ∀ (allocation : BlockAllocation) (argumentValues : List Value),
                  allocation.ArgumentsRelation arguments argumentValues →
                    ∃ v, CertiLean.Runtime.Header.Inline.Computes program base function
                        argumentValues v ∧
                      ∀ laterAllocation : BlockAllocation, laterAllocation.ValueRelation result v) :
    CalleesRun program base projectionIds code call :=
  CalleesRunWith.of_computes quiet computes (fun _ member => nomatch member)

/-- The shared case of `lean_apply_n`, at every arity, for every program and closure: under
`CalleesRunWith` at `extra`, a shared saturating application whose closure has a count that a
decrement leaves nonzero is the external call of `lean_apply_n` in
`ClosureApplicationRuntimeLayer.extend program base`, keeping the allocation relation, `CountsReady
0` and the closure blocks, from a memory that satisfies every member of `extra`, to one that does,
when every member of `extra` survives the increments of the fixed arguments (`KeepsIncrementZero`)
and the non-final release of the closure (`KeepsDecrement`). -/
theorem exists_sharedCallWith {program : CheckedProgram} {base : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {code : Name → Value}
    {call : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    {closure : SourceValue} {arguments : List SourceValue}
    {state state' : CertiLean.Runtime.State} {result : SourceValue} {memory : Memory.State}
    {closureValue : Value} {argumentValues : List Value}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (callees : CalleesRunWith program base ids code call extra)
    (shared : CertiLean.Runtime.sharedApplyClosure call closure arguments state state' result)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (counts : CountsReady 0 allocation state memory)
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (held : ∀ premise ∈ extra, premise allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related :
      allocation.ArgumentsRelation (closure :: arguments) (closureValue :: argumentValues))
    (length_eq : argumentValues.length = arity.value)
    (nonfinal : CertiLean.Runtime.SharedClosureKept closure state)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise) :
    ∃ resultValue finalMemory finalAllocation,
      (ClosureApplicationRuntimeLayer.extend program base).externalCall
          (ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context arity)
          (closureValue :: argumentValues) memory base.emptyTrace resultValue finalMemory ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation ids reserved finalAllocation state' finalMemory ∧
        CountsReady 0 finalAllocation state' finalMemory ∧
        EmbeddedClosureHeapRelation finalAllocation.embedding code state'.heap finalMemory ∧
        (∀ premise ∈ extra, premise finalAllocation state' finalMemory) ∧
        finalAllocation.ValueRelation result resultValue := by
  obtain ⟨address, object, function, fixedArgs, incremented, released, rfl, lookup, notOne,
    payload, positive, bound, sourceIncrements, release, run⟩ :=
    CertiLean.Runtime.sharedApplyClosure_iff_referenceDecrement.mp shared
  cases related with
  | cons closureRelated argumentsRelated =>
  obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp closureRelated
  have length := argumentsRelation_length argumentsRelated
  have block := closures address object function _ fixedArgs lookup payload
  obtain ⟨fixed, loads, fixedLength, fixedLoaded⟩ :=
    block.exists_closureArgumentLoads fixedArgs.length 0 (by omega)
  have fixedRelated : allocation.ArgumentsRelation fixedArgs fixed :=
    argumentsRelation_of_getElem? fixedLength fun index sourceValue targetValue sourceLookup =>
      fixedLoaded index sourceValue targetValue (by simpa using sourceLookup)
  obtain ⟨rc, rcRead, encodes⟩ := block.rcRead
  obtain ⟨incrementedMemory, fixedIncrements, incrementedRelation, incrementedCounts,
    incrementedPreserved, incrementedKeeps⟩ :=
    exists_fixedIncrements relation counts sourceIncrements fixedRelated
  obtain ⟨later, laterLookup, -, laterNonfinal⟩ :=
    sourceIncrements.keepsNonfinal lookup (nonfinal address object rfl lookup)
  have notFinal : ¬ later.header.references.Final := by
    generalize later.header.references = references at laterNonfinal
    intro final
    cases final <;> cases laterNonfinal
  obtain ⟨callMemory, closureRelease, callRelation, callCounts, releasePreserved, releaseKeeps⟩ :=
    exists_nonfinalRelease incrementedRelation incrementedCounts laterLookup notFinal release
  have callPreserved := incrementedPreserved.trans releasePreserved
  have callClosures := releaseKeeps _ (EmbeddedClosureHeapRelation.keepsDecrement code)
    (incrementedKeeps _ (EmbeddedClosureHeapRelation.keepsIncrementZero code) closures)
  have callHeld : ∀ premise ∈ extra, premise allocation released callMemory :=
    fun premise member => releaseKeeps premise (decrements premise member)
      (incrementedKeeps premise (increments premise member) (held premise member))
  obtain ⟨calleeFunction, calleeLookup, calleeType, calleeRun⟩ := callees _ _ _ _ _ run
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, silent, extended,
    returnPreserved, finalRelation, finalCounts, finalClosures, finalHeld, resultRelated⟩ :=
    calleeRun reserved allocation callMemory (fixed ++ argumentValues) callRelation callCounts
      callClosures callHeld
      (fun block member => callPreserved.validBlock (reservedValid block member))
      (argumentsRelation_append fixedRelated argumentsRelated)
  have total : fixedArgs.length + arity.value = fixedArgs.length + arguments.length := by
    omega
  exact ⟨resultValue, finalMemory, finalAllocation,
    ClosureApplicationRuntimeLayer.call_external
      (.shared rfl rfl length_eq (by rw [total]; exact bound) rcRead
        (countWord_ne_one encodes notOne)
        (block.closureTagRead (closureTag_of_wellFormed relation.sourceWellFormed lookup payload))
        (by rw [total]; exact block.arityRead)
        block.fixedCountRead block.functionRead loads fixedIncrements closureRelease calleeLookup
        (by rw [calleeType, List.length_append, total]) steps silent rfl),
    extended, callPreserved.trans returnPreserved, finalRelation, finalCounts, finalClosures,
    finalHeld, resultRelated⟩

/-- The exclusive case of `lean_apply_n`, at every arity, for every program and closure: under
`CalleesRunWith` at `extra`, an exclusive saturating application is the external call of
`lean_apply_n` in `ClosureApplicationRuntimeLayer.extend program base`, keeping the allocation
relation, `CountsReady 0` and the closure blocks, from a memory that satisfies every member of
`extra`, to one that does, when every member of `extra` survives the free of the closure
object (`KeepsRelease`). -/
theorem exists_exclusiveCallWith
    {program : CheckedProgram} {base : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {code : Name → Value}
    {call : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    {closure : SourceValue} {arguments : List SourceValue}
    {state state' : CertiLean.Runtime.State} {result : SourceValue} {memory : Memory.State}
    {closureValue : Value} {argumentValues : List Value}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (callees : CalleesRunWith program base ids code call extra)
    (exclusive :
      CertiLean.Runtime.exclusiveApplyClosure call closure arguments state state' result)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (counts : CountsReady 0 allocation state memory)
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (held : ∀ premise ∈ extra, premise allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related :
      allocation.ArgumentsRelation (closure :: arguments) (closureValue :: argumentValues))
    (length_eq : argumentValues.length = arity.value)
    (releases : ∀ premise ∈ extra, KeepsRelease premise) :
    ∃ resultValue finalMemory finalAllocation,
      (ClosureApplicationRuntimeLayer.extend program base).externalCall
          (ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context arity)
          (closureValue :: argumentValues) memory base.emptyTrace resultValue finalMemory ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation ids reserved finalAllocation state' finalMemory ∧
        CountsReady 0 finalAllocation state' finalMemory ∧
        EmbeddedClosureHeapRelation finalAllocation.embedding code state'.heap finalMemory ∧
        (∀ premise ∈ extra, premise finalAllocation state' finalMemory) ∧
        finalAllocation.ValueRelation result resultValue := by
  obtain ⟨address, object, function, fixedArgs, rfl, lookup, isExclusive, payload, positive,
    bound, run⟩ := exclusive
  cases related with
  | cons closureRelated argumentsRelated =>
  obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp closureRelated
  have length := argumentsRelation_length argumentsRelated
  have block := closures address object function _ fixedArgs lookup payload
  rw [← length] at block
  obtain ⟨targets, applyCall, targetsLength, targetsRelated⟩ :=
    block.exists_applyExclusiveCall argumentValues isExclusive
      (closureTag_of_wellFormed relation.sourceWellFormed lookup payload)
      (by rw [length]; exact positive) (by rw [length]; exact bound)
  have fits : closureAllocationBytes fixedArgs.length < 2 ^ 64 := by
    simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]
    omega
  obtain ⟨callMemory, freeing⟩ :=
    block.exists_applyOneExclusiveRelease (by rw [isExclusive]; nofun) fits
      (Memory.State.AgreesAt.refl memory _)
  obtain ⟨callRelation, callKeeps⟩ := ApplyOneExclusiveRelease.release relation lookup freeing
  obtain ⟨freedBlock, freedBlock_eq, mallocFreed⟩ := freeing
  cases freedBlock_eq
  obtain ⟨_, _, freedEquation⟩ := Memory.State.mallocFree_eq_some mallocFreed
  have callPreserved : memory.PreservesReservedBlocks reserved callMemory :=
    { frontierMonotone := by
        rw [Memory.State.nextBlock_free freedEquation]
        exact Nat.le_refl _
      agrees := fun block member =>
        Memory.State.free_agreesAt_of_ne
          (fun equal : block = allocation.embedding address =>
            relation.avoidsReserved address (relation.heapAddressBelow lookup) (equal ▸ member))
          freedEquation }
  obtain ⟨calleeFunction, calleeLookup, calleeType, calleeRun⟩ := callees _ _ _ _ _ run
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, silent, extended,
    returnPreserved, finalRelation, finalCounts, finalClosures, finalHeld, resultRelated⟩ :=
    calleeRun reserved allocation callMemory (targets ++ argumentValues) callRelation
      (CountsReady.release counts relation lookup freedEquation)
      (callKeeps _ (EmbeddedClosureHeapRelation.keepsRelease code) closures)
      (fun premise member => callKeeps premise (releases premise member) (held premise member))
      (fun block member => callPreserved.validBlock (reservedValid block member))
      (argumentsRelation_append
        (argumentsRelation_of_getElem? targetsLength fun index sourceValue targetValue
          sourceLookup => targetsRelated index sourceValue targetValue sourceLookup)
        argumentsRelated)
  have total : fixedArgs.length + arity.value = fixedArgs.length + arguments.length := by
    omega
  exact ⟨resultValue, finalMemory, finalAllocation,
    ClosureApplicationRuntimeLayer.exclusive_external length_eq applyCall
      ⟨_, rfl, mallocFreed⟩ calleeLookup
      (by rw [calleeType, List.length_append, total]) steps silent,
    extended, callPreserved.trans returnPreserved, finalRelation, finalCounts, finalClosures,
    finalHeld, resultRelated⟩

/-- **The C rule at the count that `SharedClosureKept` leaves out.** At the thread-shared count one
(count word `-1`), `lean_dec_ref` of the closure, which `lean_apply_n` runs before the call, is the
deletion loop from the closure block (`ColdRelease.released`): it frees the closure and releases its
fixed arguments. -/
theorem release_lastThreadShared {memory finalMemory : Memory.State} {block : Block} {rc : Int32}
    (count : DecRef.CountAt memory block Offset.zero rc)
    (encodes : (CertiLean.Runtime.RefCount.multiThreaded 1).Encodes rc)
    (release : DecRefRuntimeLayer.Release memory block finalMemory) :
    RefCountRuntimeLayer.Cascade memory [block] finalMemory := by
  have rc_eq : rc = -1 := Int32.toInt_inj.mp (encodes.2.2.trans (by decide))
  subst rc_eq
  cases release with
  | decrement read above =>
    cases DecRef.CountAt.unique read count
    exact absurd (by decide) above
  | persistent read => cases DecRef.CountAt.unique read count
  | cold read _ _ cold =>
    cases DecRef.CountAt.unique read count
    cases cold with
    | retained read cold =>
      cases DecRef.CountAt.unique read count
      exact absurd cold (by decide)
    | counted read cold =>
      cases DecRef.CountAt.unique read count
      exact absurd cold (by simp [show CertiLean.Runtime.RcModel.decRefCold (-1) = none by decide])
    | released _ _ cascade => exact cascade

/-- The saturating applications that the C rules match: every exclusive one, and a shared one whose
closure the release before the call keeps (`SharedClosureKept`). Of the shared closures with a live
count this leaves out the thread-shared count one. The C rule there is `release_lastThreadShared`;
no theorem here gives its deletion loop from the relations of a caller. -/
def MatchedApplyClosure
    (call : Name → List SourceValue → CertiLean.Runtime.State → CertiLean.Runtime.State →
      SourceValue → Prop)
    (closure : SourceValue) (arguments : List SourceValue)
    (state state' : CertiLean.Runtime.State) (result : SourceValue) : Prop :=
  CertiLean.Runtime.exclusiveApplyClosure call closure arguments state state' result ∨
  (CertiLean.Runtime.sharedApplyClosure call closure arguments state state' result ∧
    CertiLean.Runtime.SharedClosureKept closure state)

/--
`CountedApplicationsRefineWith runtime projectionIds code applyClosure headroom extra`: every source
application `applyClosure closure arguments state finalState result` keeps the reads of the
caller's frame, and from every world related to `state` with `CountsReady headroom`, the closure
blocks related by `code` and every member of `extra` (on a world, a source state and a target
memory), with valid `reserved` blocks and C values related to `closure :: arguments`, the external
call of `lean_apply_n` at `n = arguments.length` in `runtime` returns, with the empty trace, a
related result in a world extending the first one, in a memory that keeps the `reserved` blocks,
related to `finalState` with `CountsReady headroom`, the closure blocks related and every member of
`extra`.
-/
def CountedApplicationsRefineWith (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Lean.Name → Value)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (headroom : Nat)
    (extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)) : Prop :=
  ∀ closure arguments state finalState result,
    applyClosure closure arguments state finalState result →
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
    ∀ (arity : ClosureApplicationHeaderClight.FixedArity), arity.value = arguments.length →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (closureValue : Value) (argumentValues : List Value),
      AllocationStateRelation projectionIds reserved allocation state memory →
      CountsReady headroom allocation state memory →
      EmbeddedClosureHeapRelation allocation.embedding code state.heap memory →
      (∀ premise ∈ extra, premise allocation state memory) →
      (∀ block, reserved block → memory.validBlock block) →
      allocation.ArgumentsRelation (closure :: arguments) (closureValue :: argumentValues) →
      ∃ resultValue finalMemory finalAllocation,
        runtime.externalCall
            (ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context arity)
            (closureValue :: argumentValues) memory runtime.emptyTrace resultValue finalMemory ∧
          allocation.Extends finalAllocation ∧
          memory.PreservesReservedBlocks reserved finalMemory ∧
          AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
          CountsReady headroom finalAllocation finalState finalMemory ∧
          EmbeddedClosureHeapRelation finalAllocation.embedding code finalState.heap
            finalMemory ∧
          (∀ premise ∈ extra, premise finalAllocation finalState finalMemory) ∧
          finalAllocation.ValueRelation result resultValue

/--
`CountedApplicationsRefine runtime projectionIds code applyClosure headroom` is
`CountedApplicationsRefineWith runtime projectionIds code applyClosure headroom []`: the contract
without further premises.
-/
def CountedApplicationsRefine (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Lean.Name → Value)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (headroom : Nat) : Prop :=
  CountedApplicationsRefineWith runtime projectionIds code applyClosure headroom []

/-- Source increments change no local. -/
private theorem incrementsRead {values : List SourceValue} {state final : CertiLean.Runtime.State}
    (increments : CertiLean.Runtime.Increments values state final) (fvarId : Lean.FVarId) :
    final.read fvarId = state.read fvarId := by
  induction increments with
  | nil => rfl
  | cons first _ ih =>
      exact ih.trans (CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ first fvarId)

/-- The real instance of `CountedApplicationsRefineWith` at headroom 0, for every further premises
`extra` whose members survive the increments of the fixed arguments, the non-final release and the
free of the closure (`KeepsIncrementZero`, `KeepsDecrement`, `KeepsRelease`), every program and
every call relation whose calls run as counted callees at `extra` (`CalleesRunWith`) and keep the
caller's locals, at the matched saturating applications. -/
theorem countedApplicationsRefineWith {program : CheckedProgram} {base : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {call : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (callees : CalleesRunWith program base ids code call extra)
    (reads : ∀ name arguments state finalState result,
      call name arguments state finalState result →
        ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise) :
    CountedApplicationsRefineWith (ClosureApplicationRuntimeLayer.extend program base) ids code
      (MatchedApplyClosure call) 0 extra := by
  intro closure arguments state finalState result applied
  refine ⟨?_, fun arity length_eq reserved allocation memory closureValue argumentValues
    relation counts closures held valid related => ?_⟩
  · rcases applied with exclusive | ⟨shared, -⟩
    · obtain ⟨address, _, _, _, _, _, _, _, _, _, run⟩ := exclusive
      intro fvarId
      have erased : (state.eraseObject address).read fvarId = state.read fvarId := by
        simp [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.State.read]
      exact (reads _ _ _ _ _ run fvarId).trans erased
    · obtain ⟨address, _, _, _, incremented, released, _, _, _, _, _, _, increments, release,
        run⟩ := shared
      intro fvarId
      exact (reads _ _ _ _ _ run fvarId).trans
        ((release.preserves_read fvarId).trans (incrementsRead increments fvarId))
  · have lengths : argumentValues.length = arity.value := by
      cases related with
      | cons _ tail => exact (argumentsRelation_length tail).trans length_eq.symm
    rcases applied with exclusive | ⟨shared, nonfinal⟩
    · exact exists_exclusiveCallWith callees exclusive relation counts closures held valid related
        lengths releases
    · exact exists_sharedCallWith callees shared relation counts closures held valid related lengths
        nonfinal increments decrements

/-- The real instance of `CountedApplicationsRefine` at headroom 0, for every program, every
call relation whose calls run as counted callees (`CalleesRun`) and keep the caller's locals, at
the matched saturating applications. -/
theorem countedApplicationsRefine {program : CheckedProgram} {base : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {call : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    (callees : CalleesRun program base ids code call)
    (reads : ∀ name arguments state finalState result,
      call name arguments state finalState result →
        ∀ fvarId, finalState.read fvarId = state.read fvarId) :
    CountedApplicationsRefine (ClosureApplicationRuntimeLayer.extend program base) ids code
      (MatchedApplyClosure call) 0 :=
  countedApplicationsRefineWith callees reads (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member)

end CertiLean.CompCert.V318.Concrete.Runtime
