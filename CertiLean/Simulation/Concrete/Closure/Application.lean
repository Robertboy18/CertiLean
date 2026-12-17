/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.ClosureApplication.Shared
import CertiLean.Runtime.Concrete.ClosureApply
import CertiLean.Runtime.Header.Inline.CallSiteSteps
import CertiLean.Runtime.Header.Inline.Concrete
import CertiLean.Simulation.Concrete.Call.Module
import CertiLean.Simulation.Concrete.Closure.Counts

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
* `exists_sharedCall` and `exists_exclusiveCall`: under `CalleesRun`, a shared saturating
  application whose closure count is not final before its release, and an exclusive one whose
  callee leaves the closure object in place, are the external call of `lean_apply_n` in
  `ClosureApplicationRuntimeLayer.extend program base` (the rules `shared` and `exclusive` of
  `ClosureApplicationRuntimeLayer.Call`), keeping the allocation relation, `CountsReady 0` and the
  closure blocks, with a related result.
* `countedApplicationsRefine`: hence `CountedApplicationsRefine` at headroom 0 for those
  applications (`MatchedApplyClosure call`: for a shared one, the closure object is still in the
  heap afterwards, so its count was not final before the release), for every program and every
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
  the free of the closure (`KeepsIncrementZero`, `KeepsDecrement`, `KeepsRelease`). Each result
  without `With` is its case at `extra := []`.

Every result holds for every program, every closure, every arity and every `n`. Claim level (1).
-/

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

/-- **The closure block of an exclusive application (claim level (1)).** Let
`exclusiveApplyClosure call closure arguments state state' result` hold, the closure objects of
`state.heap` be related to their blocks in `memory` with the code map `code`, and the C values
`closureValue :: argumentValues` be related to `closure :: arguments` in `allocation`. Then the
closure is the heap address `address` of an object of `function` with the fixed arguments
`fixedArgs`; `closureValue` is the pointer to its block; `lean_apply_n` on `closureValue` and
`argumentValues` reaches the exclusive saturating call of `code function` on `targets ++
argumentValues` (`ApplyExclusiveCall`), where `targets ++ argumentValues` is related to
`fixedArgs ++ arguments`; `call function (fixedArgs ++ arguments)` goes from `state` to
`returnState` with `result`, and `state'` is `returnState` with the closure object erased. -/
theorem decode_exclusiveApplyClosure
    {call : Name → List SourceValue → CertiLean.Runtime.State → CertiLean.Runtime.State →
      SourceValue → Prop}
    {closure : SourceValue} {arguments : List SourceValue}
    {state state' : CertiLean.Runtime.State} {result : SourceValue}
    {allocation : BlockAllocation} {code : Name → Value} {memory : Memory.State}
    {closureValue : Value} {argumentValues : List Value}
    (applied :
      CertiLean.Runtime.exclusiveApplyClosure call closure arguments state state' result)
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (related :
      allocation.ArgumentsRelation (closure :: arguments) (closureValue :: argumentValues)) :
    ∃ address function fixedArgs returnState targets,
      closureValue = .pointer (allocation.embedding address) Offset.zero ∧
        ApplyExclusiveCall memory closureValue argumentValues (code function)
          (targets ++ argumentValues) fixedArgs.length ∧
        allocation.ArgumentsRelation (fixedArgs ++ arguments) (targets ++ argumentValues) ∧
        call function (fixedArgs ++ arguments) state returnState result ∧
        state' = returnState.eraseObject address := by
  obtain ⟨address, object, function, fixedArgs, returnState, rfl, lookup, exclusive, payload,
    positive, bound, run, rfl⟩ := applied
  cases related with
  | cons closureRelated argumentsRelated =>
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp closureRelated
    have length := argumentsRelation_length argumentsRelated
    have block := closures address object function _ fixedArgs lookup payload
    rw [← length] at block
    obtain ⟨targets, applyCall, targetsLength, targetsRelated⟩ :=
      block.exists_applyExclusiveCall argumentValues exclusive (by rw [length]; exact positive)
        (by rw [length]; exact bound)
    exact ⟨address, function, fixedArgs, returnState, targets, rfl, applyCall,
      argumentsRelation_append (argumentsRelation_of_getElem? targetsLength targetsRelated)
        argumentsRelated, run, rfl⟩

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

/-- **The closure block of a shared application (claim level (1)).** Let
`sharedApplyClosure call closure arguments state state' result` hold, the closure objects of
`state.heap` be related to their blocks in `memory` with the code map `code`, and the C values
`closureValue :: argumentValues` be related to `closure :: arguments` in `allocation`. Then the
closure is the heap address `address` of an object of `function` with the fixed arguments
`fixedArgs`; `closureValue` is the pointer to its block, whose count word `count` is not 1, whose
`m_arity` is `fixedArgs.length + argumentValues.length` (at most `closureMaxArgs`, with
`argumentValues` nonempty), whose `m_num_fixed` is `fixedArgs.length`, whose `m_fun` is
`code function`, and whose `m_objs` load as `fixed`, related to `fixedArgs`; the source increments
`fixedArgs` from `state` to `incremented`, calls `function` on `fixedArgs ++ arguments` from there
to `returnState` with `result`, and decrements the closure from `returnState` to `state'`. -/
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
    ∃ address function fixedArgs incremented returnState fixed count,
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
        call function (fixedArgs ++ arguments) incremented returnState result ∧
        CertiLean.Runtime.ReferenceDecrement (.heap address) 1 false false none returnState
          state' := by
  obtain ⟨address, object, function, fixedArgs, incremented, returnState, rfl, lookup, notOne,
    payload, positive, bound, increments, run, release⟩ :=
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
    exact ⟨address, function, fixedArgs, incremented, returnState, fixed, rc.toUInt32, rfl,
      rcRead, countWord_ne_one encodes notOne, by rw [length]; exact positive,
      by rw [length]; exact bound, block.arityRead, block.fixedCountRead, block.functionRead,
      loads,
      argumentsRelation_of_getElem? fixedLength fun index sourceValue targetValue sourceLookup =>
        fixedRelated index sourceValue targetValue (by simpa using sourceLookup),
      increments, run, release⟩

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

/-- The shared case of `lean_apply_n` at further premises: as `exists_sharedCall`, under
`CalleesRunWith` at `extra`, from a memory that satisfies every member of `extra`, to one that does,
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
    (live : ∀ address returnState, closure = .heap address →
      CertiLean.Runtime.ReferenceDecrement (.heap address) 1 false false none returnState
        state' →
      ∃ returned, returnState.heap address = some returned ∧
        ¬ returned.header.references.Final)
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
  obtain ⟨address, object, function, fixedArgs, incremented, returnState, rfl, lookup, notOne,
    payload, positive, bound, sourceIncrements, run, release⟩ :=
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
  obtain ⟨callMemory, fixedIncrements, callRelation, callCounts, callPreserved, callKeeps⟩ :=
    exists_fixedIncrements relation counts sourceIncrements fixedRelated
  have callClosures :=
    callKeeps _ (EmbeddedClosureHeapRelation.keepsIncrementZero code) closures
  have callHeld : ∀ premise ∈ extra, premise allocation incremented callMemory :=
    fun premise member => callKeeps premise (increments premise member) (held premise member)
  obtain ⟨calleeFunction, calleeLookup, calleeType, calleeRun⟩ := callees _ _ _ _ _ run
  obtain ⟨resultValue, returnMemory, returnAllocation, traces, steps, silent, extended,
    returnPreserved, returnRelation, returnCounts, returnClosures, returnHeld, resultRelated⟩ :=
    calleeRun reserved allocation callMemory (fixed ++ argumentValues) callRelation callCounts
      callClosures callHeld
      (fun block member => callPreserved.validBlock (reservedValid block member))
      (argumentsRelation_append fixedRelated argumentsRelated)
  obtain ⟨returned, returnLookup, notFinal⟩ := live address returnState rfl release
  obtain ⟨finalMemory, finalRelease, finalRelation, finalCounts, finalPreserved, finalKeeps⟩ :=
    exists_nonfinalRelease returnRelation returnCounts returnLookup notFinal release
  have embedding_eq : returnAllocation.embedding address = allocation.embedding address :=
    extended.toBlock_eq below
  rw [embedding_eq] at finalRelease
  have total : fixedArgs.length + arity.value = fixedArgs.length + arguments.length := by
    omega
  refine ⟨resultValue, finalMemory, returnAllocation,
    ClosureApplicationRuntimeLayer.call_external
      (.shared rfl rfl length_eq (by rw [total]; exact bound) rcRead
        (countWord_ne_one encodes notOne) (by rw [total]; exact block.arityRead)
        block.fixedCountRead block.functionRead loads fixedIncrements calleeLookup
        (by rw [calleeType, List.length_append, total]) steps silent rfl finalRelease),
    extended, (callPreserved.trans returnPreserved).trans finalPreserved, finalRelation,
    finalCounts, finalKeeps _ (EmbeddedClosureHeapRelation.keepsDecrement code) returnClosures,
    fun premise member =>
      finalKeeps premise (decrements premise member) (returnHeld premise member),
    resultRelated⟩

/-- The external call of `lean_apply_n` at no further premise: the conclusion of
`exists_sharedCallWith` or `exists_exclusiveCallWith` without its conjunct on the further premises
(the seventh of eight). -/
private theorem externalCall_of_nil {α β γ : Sort _}
    {called extended framed relatedState counted closed held valued : α → β → γ → Prop}
    (call : ∃ a b c, called a b c ∧ extended a b c ∧ framed a b c ∧ relatedState a b c ∧
      counted a b c ∧ closed a b c ∧ held a b c ∧ valued a b c) :
    ∃ a b c, called a b c ∧ extended a b c ∧ framed a b c ∧ relatedState a b c ∧
      counted a b c ∧ closed a b c ∧ valued a b c :=
  let ⟨a, b, c, h₁, h₂, h₃, h₄, h₅, h₆, _, h₇⟩ := call
  ⟨a, b, c, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

/-- The shared case of `lean_apply_n`, at every arity, for every program and closure: under
`CalleesRun`, a shared saturating application whose closure count before its release is not final
is the external call of `lean_apply_n` in `ClosureApplicationRuntimeLayer.extend program base`,
keeping the allocation relation, `CountsReady 0` and the closure blocks. -/
theorem exists_sharedCall {program : CheckedProgram} {base : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {code : Name → Value}
    {call : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    {closure : SourceValue} {arguments : List SourceValue}
    {state state' : CertiLean.Runtime.State} {result : SourceValue} {memory : Memory.State}
    {closureValue : Value} {argumentValues : List Value}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    (callees : CalleesRun program base ids code call)
    (shared : CertiLean.Runtime.sharedApplyClosure call closure arguments state state' result)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (counts : CountsReady 0 allocation state memory)
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related :
      allocation.ArgumentsRelation (closure :: arguments) (closureValue :: argumentValues))
    (length_eq : argumentValues.length = arity.value)
    (live : ∀ address returnState, closure = .heap address →
      CertiLean.Runtime.ReferenceDecrement (.heap address) 1 false false none returnState
        state' →
      ∃ returned, returnState.heap address = some returned ∧
        ¬ returned.header.references.Final) :
    ∃ resultValue finalMemory finalAllocation,
      (ClosureApplicationRuntimeLayer.extend program base).externalCall
          (ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context arity)
          (closureValue :: argumentValues) memory base.emptyTrace resultValue finalMemory ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation ids reserved finalAllocation state' finalMemory ∧
        CountsReady 0 finalAllocation state' finalMemory ∧
        EmbeddedClosureHeapRelation finalAllocation.embedding code state'.heap finalMemory ∧
        finalAllocation.ValueRelation result resultValue :=
  externalCall_of_nil <| exists_sharedCallWith callees shared relation counts closures
    (fun _ member => nomatch member) reservedValid related length_eq live
    (fun _ member => nomatch member) (fun _ member => nomatch member)

/-- The exclusive case of `lean_apply_n` at further premises: as `exists_exclusiveCall`, under
`CalleesRunWith` at `extra`, from a memory that satisfies every member of `extra`, to one that does,
when every member of `extra` survives the free of the closure object (`KeepsRelease`). -/
theorem exists_exclusiveCallWith {program : CheckedProgram} {base : Runtime.Interface}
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
    (kept : ∀ (address : SourceAddress) name callArguments returnState returned,
      closure = .heap address → call name callArguments state returnState returned →
        returnState.heap address = state.heap address)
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
  obtain ⟨address, object, function, fixedArgs, returnState, rfl, lookup, isExclusive, payload,
    positive, bound, run, rfl⟩ := exclusive
  cases related with
  | cons closureRelated argumentsRelated =>
  obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp closureRelated
  have length := argumentsRelation_length argumentsRelated
  have block := closures address object function _ fixedArgs lookup payload
  rw [← length] at block
  obtain ⟨targets, applyCall, targetsLength, targetsRelated⟩ :=
    block.exists_applyExclusiveCall argumentValues isExclusive (by rw [length]; exact positive)
      (by rw [length]; exact bound)
  obtain ⟨calleeFunction, calleeLookup, calleeType, calleeRun⟩ := callees _ _ _ _ _ run
  obtain ⟨resultValue, returnMemory, returnAllocation, traces, steps, silent, extended,
    returnPreserved, returnRelation, returnCounts, returnClosures, returnHeld, resultRelated⟩ :=
    calleeRun reserved allocation memory (targets ++ argumentValues) relation counts closures held
      reservedValid
      (argumentsRelation_append
        (argumentsRelation_of_getElem? targetsLength fun index sourceValue targetValue
          sourceLookup => targetsRelated index sourceValue targetValue sourceLookup)
        argumentsRelated)
  have returnLookup : returnState.heap address = some object :=
    (kept address _ _ returnState _ rfl run).trans lookup
  have embedding_eq : returnAllocation.embedding address = allocation.embedding address :=
    extended.toBlock_eq below
  have returnBlock := returnClosures address object function _ fixedArgs returnLookup payload
  have fits : closureAllocationBytes fixedArgs.length < 2 ^ 64 := by
    simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]
    omega
  obtain ⟨finalMemory, freeing⟩ :=
    returnBlock.exists_applyOneExclusiveRelease fits (Memory.State.AgreesAt.refl returnMemory _)
  obtain ⟨finalRelation, finalKeeps⟩ :=
    ApplyOneExclusiveRelease.release returnRelation returnLookup freeing
  obtain ⟨freedBlock, freedBlock_eq, mallocFreed⟩ := freeing
  cases freedBlock_eq
  obtain ⟨_, _, freedEquation⟩ := Memory.State.mallocFree_eq_some mallocFreed
  have freeFrame : returnMemory.PreservesReservedBlocks reserved finalMemory :=
    { frontierMonotone := by
        rw [Memory.State.nextBlock_free freedEquation]
        exact Nat.le_refl _
      agrees := fun block member =>
        Memory.State.free_agreesAt_of_ne
          (fun equal : block = returnAllocation.embedding address =>
            returnRelation.avoidsReserved address (returnRelation.heapAddressBelow returnLookup)
              (equal ▸ member))
          freedEquation }
  have total : fixedArgs.length + arity.value = fixedArgs.length + arguments.length := by
    omega
  have freeing : ApplyOneExclusiveRelease (.pointer (allocation.embedding address) Offset.zero)
      returnMemory finalMemory := ⟨_, by rw [embedding_eq], mallocFreed⟩
  refine ⟨resultValue, finalMemory, returnAllocation,
    ClosureApplicationRuntimeLayer.exclusive_external length_eq applyCall calleeLookup
      (by rw [calleeType, List.length_append, total]) steps silent freeing,
    extended, returnPreserved.trans freeFrame, finalRelation,
    CountsReady.release returnCounts returnRelation returnLookup freedEquation,
    finalKeeps _ (EmbeddedClosureHeapRelation.keepsRelease code) returnClosures,
    fun premise member =>
      finalKeeps premise (releases premise member) (returnHeld premise member),
    resultRelated⟩

/-- The exclusive case of `lean_apply_n`, at every arity, for every program and closure: under
`CalleesRun`, an exclusive saturating application whose callee leaves the closure object in place
is the external call of `lean_apply_n` in `ClosureApplicationRuntimeLayer.extend program base`,
keeping the allocation relation, `CountsReady 0` and the closure blocks. -/
theorem exists_exclusiveCall {program : CheckedProgram} {base : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {code : Name → Value}
    {call : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    {closure : SourceValue} {arguments : List SourceValue}
    {state state' : CertiLean.Runtime.State} {result : SourceValue} {memory : Memory.State}
    {closureValue : Value} {argumentValues : List Value}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    (callees : CalleesRun program base ids code call)
    (exclusive :
      CertiLean.Runtime.exclusiveApplyClosure call closure arguments state state' result)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (counts : CountsReady 0 allocation state memory)
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related :
      allocation.ArgumentsRelation (closure :: arguments) (closureValue :: argumentValues))
    (length_eq : argumentValues.length = arity.value)
    (kept : ∀ (address : SourceAddress) name callArguments returnState returned,
      closure = .heap address → call name callArguments state returnState returned →
        returnState.heap address = state.heap address) :
    ∃ resultValue finalMemory finalAllocation,
      (ClosureApplicationRuntimeLayer.extend program base).externalCall
          (ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context arity)
          (closureValue :: argumentValues) memory base.emptyTrace resultValue finalMemory ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation ids reserved finalAllocation state' finalMemory ∧
        CountsReady 0 finalAllocation state' finalMemory ∧
        EmbeddedClosureHeapRelation finalAllocation.embedding code state'.heap finalMemory ∧
        finalAllocation.ValueRelation result resultValue :=
  externalCall_of_nil <| exists_exclusiveCallWith callees exclusive relation counts closures
    (fun _ member => nomatch member) reservedValid related length_eq kept
    (fun _ member => nomatch member)

/-- A generic decrement of the object at `address` after which the heap still holds an object at
`address` found a live count there: a final count would have freed it, and the rest of the release
frees and recounts objects but allocates none. -/
private theorem liveBeforeRelease {address : SourceAddress}
    {returnState state' : CertiLean.Runtime.State}
    (decrement : CertiLean.Runtime.ReferenceDecrement (.heap address) 1 false false none
      returnState state')
    (survives : (state'.heap address).isSome) :
    ∃ returned, returnState.heap address = some returned ∧
      ¬ returned.header.references.Final := by
  cases decrement with
  | genericHeap _ release =>
  cases release with
  | tail step rest =>
  cases step with
  | uncounted lookup references =>
      have notFinal : ∀ {count : CertiLean.Runtime.RefCount}, count = .uncounted →
          ¬ count.Final := by
        rintro count rfl final
        cases final
      exact ⟨_, lookup, notFinal references⟩
  | nonfinal lookup decremented =>
      have notFinal : ∀ {count next : CertiLean.Runtime.RefCount},
          count.decrementNonfinal = some next → ¬ count.Final := by
        intro count next decrement final
        cases final <;> simp [CertiLean.Runtime.RefCount.decrementNonfinal] at decrement
      exact ⟨_, lookup, notFinal decremented⟩
  | final _ _ _ =>
      obtain ⟨object, found⟩ := Option.isSome_iff_exists.mp survives
      obtain ⟨_, erased⟩ := rest.countErasure.objects address object found
      simp [CertiLean.Runtime.State.eraseObject] at erased

/-- The saturating applications whose end the present C rules match: an exclusive one where every
call of `call` from `state` leaves the closure object in place (so the free of `lean_apply_n`
frees the object that the source erases), or a shared one after which the closure object is still
in the heap (so its release is a non-final decrement; no C rule frees a closure in that release
yet). -/
def MatchedApplyClosure
    (call : Name → List SourceValue → CertiLean.Runtime.State → CertiLean.Runtime.State →
      SourceValue → Prop)
    (closure : SourceValue) (arguments : List SourceValue)
    (state state' : CertiLean.Runtime.State) (result : SourceValue) : Prop :=
  (CertiLean.Runtime.exclusiveApplyClosure call closure arguments state state' result ∧
    ∀ (address : SourceAddress) name callArguments returnState returned,
      closure = .heap address → call name callArguments state returnState returned →
        returnState.heap address = state.heap address) ∨
  (CertiLean.Runtime.sharedApplyClosure call closure arguments state state' result ∧
    ∀ address : SourceAddress, closure = .heap address → (state'.heap address).isSome)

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
  · rcases applied with ⟨exclusive, -⟩ | ⟨shared, -⟩
    · obtain ⟨address, _, _, _, returnState, _, _, _, _, _, _, run, rfl⟩ := exclusive
      intro fvarId
      have erased : (returnState.eraseObject address).read fvarId = returnState.read fvarId := by
        simp [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.State.read]
      exact erased.trans (reads _ _ _ _ _ run fvarId)
    · obtain ⟨address, _, _, _, incremented, returnState, _, _, _, _, _, _, increments, run,
        release⟩ := shared
      intro fvarId
      exact (release.preserves_read fvarId).trans
        ((reads _ _ _ _ _ run fvarId).trans (incrementsRead increments fvarId))
  · have lengths : argumentValues.length = arity.value := by
      cases related with
      | cons _ tail => exact (argumentsRelation_length tail).trans length_eq.symm
    rcases applied with ⟨exclusive, kept⟩ | ⟨shared, survives⟩
    · exact exists_exclusiveCallWith callees exclusive relation counts closures held valid related
        lengths kept releases
    · exact exists_sharedCallWith callees shared relation counts closures held valid related lengths
        (fun address _ closure_eq decrement =>
          liveBeforeRelease decrement (survives address closure_eq))
        increments decrements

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
