/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ObjTag

/-!
# The counted calls of generated functions with object `cases` in front of closure applications

The calls of generated functions whose bodies `ClosureCasesReadyOn` certifies
(`Closure/ObjTag.lean`):

* `ClosureCasesReadyWith.closureCountedCallRunTo`: the counted call of a generated function whose
  body is such a code, from the caller states of `ClosureCasesReady.closureCountedCallRunTo` whose
  arguments that `tagged` selects are, when `applies` is `true`, apart from those that `keep`
  selects, at the entries of the arguments at the parameters that are not void
  (`nonvoidEntries`); `ClosureCasesReadyWith.closureCountedCallRunToWith` is the same at further
  entry premises `extra` of the caller, under the laws of
  `ClosureCasesReadyWith.closureCountedRecursiveWith` and with `extra` read through the heap only,
  and `ClosureCasesReadyWith.closureCountedCallRunTo` is it at `extra := []`;
  `ClosureCasesReady.closureCountedCallRunTo` is the same at `applies := false`, from all the
  arguments: the
  call of a generated function whose body is such a code on the parameters that `tagged` and
  `shared` select, from every caller state whose arguments of the parameters that `keep` selects
  are `Runtime.ArgumentsReady` at `closures`, whose counts have room for `room`, whose arguments
  of the parameters that `tagged` selects are constructor values and whose arguments of the
  parameters that `shared` selects are `SharedValues` (claim level (1)), at `closures := true`
  when `shared` selects no parameter; its `ClosureCountedCallRun.of_aboveTo` is the call without
  the counts after the return;
* `ClosureOwnedBodyReady.closureCountedCallRun`: the same for a body certified by
  `ClosureOwnedBodyReady`, with no tagged and no shared parameter
  (`ClosureCasesReadyWith.owned`), at every `closures`, without the counts after the return.

The results hold for every program, runtime, primitives, continuation and code map.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain

namespace ClosureCasesReady

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {code : Name → Value}
  (checkedProgramInput : program.input = certified.program)
  {R : Source.CallRel (Runtime.model primitives)}
  (closed :
    ∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result)
  (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
  (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
  (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
  (resultsObjects :
    ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
      {state finalState : Runtime.State} {result : Runtime.Value},
      primitives.applyClosure closureValue values state finalState result → result.IsObject)

include checkedProgramInput closed refined entries applications resultsObjects

/--
**The counted call of a generated function whose body has `cases` on parameters of any kind, at
further entry premises.**

Under the premises of `ClosureCasesReadyWith.closureCountedCallRunToWith`, when the body
`callee.code` is certified by `ClosureCasesReadyOn … paps applies` with the locals of the
parameters that `kinded` selects as the discriminants of any kind, on the owned locals of the
parameters that `keep` selects, no borrowed local, the room `room` and the locals of the parameters
that `tagged` and `shared` select, every terminating run of it is the same
`CountedClightCallRunAboveTo` of `callee.lowered.function`, when moreover the arguments that
`kinded` selects are tagged scalars whose payload is below `2^32` or heap values (`kinds`) and,
when `kinded` selects a parameter, a member of `extra` gives `OtherHeaders` (`others`). The entry
fact is that of `ClosureCasesReadyWith.closureCountedCallRunToWith` with `KindedBounded` of the
bound state, which reads the arguments that `kinded` selects at those parameters
(`keptArguments_of_bindParams`); the call is
`CountedClightCallRunAboveTo.of_closureCountedRecursiveWith` of
`ClosureCasesReadyOn.closureCountedRecursiveOn` at no self tail call (`tails := false`). The
locals of `spines` hold spine values at the entry when the arguments do at their parameters
(`spined`, `ParametersSpines`; `LiveSpines.of_enter`).
The body may also have contract call `let`s of the map `contracts` of the contract primitives to
their C functions, when the typed calls of the primitives refine over `contracts` from the worlds
of `CountsReady 0`, the closure blocks and `extra` (`contractsRefine`, which holds by default at
the empty map `contracts := fun _ => none`).
-/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.closureCountedCallRunToOn
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (callee : GeneratedCallee program runtime)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (heaps :
      ∀ premise ∈ extra, ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory : Memory.State⦄,
        premise allocation source memory → later.heap = source.heap →
          premise allocation later memory)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (keep tagged shared kinded : Param .impure → Bool) {applies : Bool} {room : Nat}
    {closures : Bool} {spines : List (FVarId × List Nat)}
    {contracts : Name → Option Clight.Function}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies ((callee.declaration.params.toList.filter kinded).map Param.fvarId) false
        spines contracts
        ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
        ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code)
    (others :
      (callee.declaration.params.toList.filter kinded).map Param.fvarId ≠ [] →
        ∃ premise ∈ extra, ∀ allocation state memory, premise allocation state memory →
          OtherHeaders allocation.embedding state.heap memory)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit room state)
    (tags :
      ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value)
    (kinds :
      ∀ value ∈ keptArguments kinded callee.declaration.params.toList arguments,
        value.ObjectCaseTagBounded)
    (spined : ParametersSpines spines state callee.declaration.params.toList arguments)
    (apart :
      applies = true → ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ∀ address, value = .heap address →
          ¬ CertiLean.Runtime.Reaches state
            (keptArguments keep callee.declaration.params.toList arguments) address)
    (sharedArguments :
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState))
    (contractsRefine :
      CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds P
        contracts primitives.call := by
      exact fun _ _ _ _ _ _ _ mapped => nomatch mapped) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ extra, premise allocation sourceState memory)
      (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  obtain ⟨reads, heap_eq, -, -⟩ := keptArguments_of_bindParams tagged nodup bound
  obtain ⟨sharedReads, -, -, -⟩ := keptArguments_of_bindParams shared nodup bound
  obtain ⟨kindedReads, -, -, -⟩ := keptArguments_of_bindParams kinded nodup bound
  exact CountedClightCallRunAboveTo.of_closureCountedRecursiveWith callee above
    (primitives := { primitives with call := R })
    (fun _ allocated _ _ _ =>
      ClosureCasesReadyOn.closureCountedRecursiveOn checkedProgramInput closed refined entries
        applications resultsObjects baseContext_eq codePointers ready callee.returnTypesReady
        (fun isTrue => by simp [List.filter_eq_nil_iff, sharedClosures isTrue]) allocated
        applicationsWith preserves decrements releases erases frees increments letAssigns others
        (fun allowed => absurd allowed Bool.false_ne_true) contractsRefine)
    preserves heaps bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    ⟨⟨CertiLean.Runtime.OwnedLocalsReady.of_bindParamsKept keep nodup bound
          (entry.of_heap_eq (state' := Source.Model.enter state) rfl rfl),
        fits.of_heap_eq (CertiLean.Runtime.State.heap_next_of_bindParams bound).1⟩,
      fun _ member value read =>
        ObjectTagDiscriminant.of_heap_eq (state := state) heap_eq
          (tags value (reads ▸ List.mem_filterMap.mpr ⟨_, member, read⟩)),
      by rw [sharedReads]; exact sharedArguments.of_heap_eq (state := state) heap_eq,
      fun allowed => TaggedApart.of_bindParams keep tagged nodup bound fun value member =>
        ⟨ObjectTagDiscriminant.of_heap_eq (state := state) rfl (tags value member),
          fun address eq reaches => apart allowed value member address eq
            (CertiLean.Runtime.ReachesWith.of_heap_eq (state' := Source.Model.enter state) rfl
              reaches)⟩,
      fun _ member value read =>
        kinds value (kindedReads ▸ List.mem_filterMap.mpr ⟨_, member, read⟩),
      LiveSpines.of_enter nodup spined bound⟩
    execution

/--
**The counted call of a generated function that releases owned parameters, applies closures or
begins with object `cases` before it applies closures, at further entry premises.**

Under the premises of `ClosureCasesReady.closureCountedRecursive`, when the body `callee.code` is
certified by `ClosureCasesReadyWith … paps applies` on the owned locals of the parameters that
`keep` selects, no borrowed local, the room `room` and the locals of the parameters that `tagged`
and `shared` select, every terminating run of it, in the model of `primitives` with the calls `R`,
entered with arguments of the parameter types bound in the frame `Source.Model.enter state` under
distinct parameter names, to `result` in `bodyState`, is a `CountedClightCallRunAboveTo` of
`callee.lowered.function` from headroom 0 to headroom 0, from the caller worlds of every `above`,
from `state` to `Source.Model.leave state bodyState` with `result`: from every caller whose memory
has the counts of `state` (`CountsReady 0`), relates its closure objects to their blocks by `code`
and meets every member of `extra`, the call returns with `CountsReady 0` of the final state, under
the premises on the arguments of `ClosureCasesReadyWith.closureCountedCallRunTo` (`entry`, `fits`,
`tags`, `apart`, `sharedArguments`, `sharedClosures`), when the closure applications of the
certificate keep the members of `extra` (`applicationsWith`), every member of `extra` has the laws
of `ClosureCasesReadyWith.closureCountedRecursiveWith` (`preserves`, `decrements`, `releases`,
`erases`, `frees`, `increments`, `letAssigns`) and reads the source state only through its heap
(`heaps`). The entry fact is that of `ClosureCasesReadyWith.closureCountedCallRunTo`; the call is
`CountedClightCallRunAboveTo.of_closureCountedRecursiveWith` of
`ClosureCasesReadyWith.closureCountedRecursiveWith`, from the entries of the arguments at the
parameters that are not void (`nonvoidEntries`), the arguments that the C function takes. It is
`ClosureCasesReadyOn.closureCountedCallRunToOn` at no parameter of any kind
(`kinded := fun _ => false`).
-/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyWith.closureCountedCallRunToWith
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (callee : GeneratedCallee program runtime)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (heaps :
      ∀ premise ∈ extra, ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory : Memory.State⦄,
        premise allocation source memory → later.heap = source.heap →
          premise allocation later memory)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (keep tagged shared : Param .impure → Bool) {applies : Bool} {room : Nat} {closures : Bool}
    (ready :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
        paps applies ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
        ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit room state)
    (tags :
      ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value)
    (apart :
      applies = true → ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ∀ address, value = .heap address →
          ¬ CertiLean.Runtime.Reaches state
            (keptArguments keep callee.declaration.params.toList arguments) address)
    (sharedArguments :
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ extra, premise allocation sourceState memory)
      (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  have none_eq :
      (callee.declaration.params.toList.filter fun _ => false).map Param.fvarId = [] := by
    simp
  exact ClosureCasesReadyOn.closureCountedCallRunToOn checkedProgramInput closed refined entries
    applications resultsObjects above callee applicationsWith preserves decrements releases erases
    frees increments letAssigns heaps baseContext_eq codePointers keep tagged shared
    (fun _ => false) (by rw [none_eq]; exact ready) (fun nonempty => absurd none_eq nonempty)
    (spines := []) (contracts := fun _ => none) entry fits tags
    (by rw [keptArguments_false typed]; exact fun _ member => nomatch member)
    (fun _ _ _ _ member => nomatch member) apart
    sharedArguments sharedClosures nodup typed bound execution

/--
**The counted call of a generated function that releases owned parameters, applies closures or
begins with object `cases` before it applies closures (claim level (1)).** It is
`ClosureCasesReadyWith.closureCountedCallRunToWith` at `extra := []`, with `applications` as both
application contracts.

Under the premises of `ClosureCasesReady.closureCountedRecursive`, when the body `callee.code` is
certified by `ClosureCasesReadyWith … paps applies` on the owned locals of the parameters that
`keep` selects, no borrowed local, the room `room` and the locals of the parameters that `tagged`
and `shared` select, every terminating run of it, in the model of `primitives` with the calls `R`,
entered with arguments of the parameter types bound in the frame `Source.Model.enter state` under
distinct parameter names, to `result` in `bodyState`, is a `CountedClightCallRunAboveTo` of
`callee.lowered.function` from headroom 0 to headroom 0, from the caller worlds of every `above`,
from `state` to `Source.Model.leave state bodyState` with `result`: from every caller whose memory
has the counts of `state` (`CountsReady 0`) and relates its closure objects to their blocks by
`code`, the call returns with `CountsReady 0` of the final state, when the arguments that `keep`
selects are `Runtime.ArgumentsReady` at `closures` in `state` (`entry`), its counts have room for
`room` (`fits`), the arguments that `tagged` selects are constructor values in `state` (`tags`)
whose objects, when `applies` is `true`, the arguments that `keep` selects do not reach (`apart`),
and the arguments that `shared` selects are `SharedValues` in `state` (`sharedArguments`), where
`closures` is `false` when `shared` selects a parameter (`sharedClosures`). The entry fact is
`OwnedLocalsReady.of_bindParamsKept` with `CountsFit` of the bound state, whose heap is that of
`state` (`State.heap_next_of_bindParams`), the constructor values and the `SharedValues` that
binding reads from the tagged and the shared locals (`keptArguments_of_bindParams`), and their
`TaggedApart` (`TaggedApart.of_bindParams`), from the entries of the arguments at the parameters
that are not void (`nonvoidEntries`), the arguments that the C function takes. It is the run of a
callee with owned parameters that a caller holding those arguments can use, as the counts after
the return are part of it.
-/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyWith.closureCountedCallRunTo
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (keep tagged shared : Param .impure → Bool) {applies : Bool} {room : Nat} {closures : Bool}
    (ready :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
        paps applies ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
        ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit room state)
    (tags :
      ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value)
    (apart :
      applies = true → ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ∀ address, value = .heap address →
          ¬ CertiLean.Runtime.Reaches state
            (keptArguments keep callee.declaration.params.toList arguments) address)
    (sharedArguments :
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary aboveHolds relation counts closureBlocks valid related casted
  exact ClosureCasesReadyWith.closureCountedCallRunToWith checkedProgramInput closed refined
    entries applications resultsObjects above callee baseContext_eq codePointers keep tagged shared
    ready entry fits tags apart sharedArguments sharedClosures nodup typed bound execution
    (extra := []) (applicationsWith := applications) (preserves := fun _ member => nomatch member)
    (decrements := fun _ member => nomatch member) (releases := fun _ member => nomatch member)
    (erases := fun _ member => nomatch member) (frees := fun _ member => nomatch member)
    (increments := fun _ member => nomatch member) (letAssigns := fun _ member => nomatch member)
    (heaps := fun _ member => nomatch member) reserved allocation memory argumentValues caller
    callerLocals callerTemps continuation temporary aboveHolds relation counts
    ⟨closureBlocks, fun _ member => nomatch member⟩ valid related casted

/--
**The counted call of a generated function that releases owned parameters or begins with object
`cases` before it applies closures (claim level (1)).** It is
`ClosureCasesReadyWith.closureCountedCallRunTo` at `applies := false`, whose premise `apart` is
vacuous: under the premises of `closureCountedRecursive`, when the body `callee.code` is certified
by `ClosureCasesReady … paps` on the owned locals of the parameters that `keep` selects, no
borrowed local, the room `room` and the locals of the parameters that `tagged` and `shared` select,
every terminating run of it, entered with arguments of the parameter types bound in the frame
`Source.Model.enter state` under distinct parameter names, to `result` in `bodyState`, is a
`CountedClightCallRunAboveTo` of `callee.lowered.function` from headroom 0 to headroom 0, from the
caller worlds of every `above`, from `state` to `Source.Model.leave state bodyState` with `result`,
when the arguments that `keep` selects are `Runtime.ArgumentsReady` at `closures` in `state`
(`entry`), its counts have room for `room` (`fits`), the arguments that `tagged` selects are
constructor values in `state` (`tags`) and the arguments that `shared` selects are `SharedValues`
in `state` (`sharedArguments`), where `closures` is `false` when `shared` selects a parameter
(`sharedClosures`). The run is stated from all the arguments, by
`CountedClightCallRunAboveTo.allArguments` from the run at the non-void entries.
-/
theorem closureCountedCallRunTo
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (keep tagged shared : Param .impure → Bool) {room : Nat} {closures : Bool}
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions callee
        paps ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
        ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit room state)
    (tags :
      ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value)
    (sharedArguments :
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0 arguments state
      (Source.Model.leave state bodyState) result :=
  CountedClightCallRunAboveTo.allArguments (bindParams_length_eq_of_some bound)
    callee.parameters_length
    (ClosureCasesReadyWith.closureCountedCallRunTo checkedProgramInput closed refined entries
      applications resultsObjects above callee baseContext_eq codePointers keep tagged shared ready
      entry fits tags nofun sharedArguments sharedClosures nodup typed bound execution)

/--
**The call of a generated function that releases owned parameters before it applies closures
(claim level (1)).**

Under the premises of `ClosureOwnedBodyReady.closureCountedRecursive` (`codePointers` among
them), when the body `callee.code` is certified by `ClosureOwnedBodyReady … paps` on the owned
locals of the parameters
that `keep` selects, with no borrowed local, and the room `room`, every terminating run of it, in
the model of `primitives` with the calls `R`, entered with arguments of the parameter types bound in
the frame `Source.Model.enter state` under distinct parameter names, to `result` in `bodyState`, is
a `ClosureCountedCallRun` of `callee.lowered.function` at `code` and headroom 0, from `state` to
`Source.Model.leave state bodyState` with `result`, when the selected arguments are
`Runtime.ArgumentsReady` at `closures` in `state` (`entry`, at any `closures`) and its counts have
room for `room` (`fits`). The other arguments, closures among them, are unconstrained. It is
`ClosureCasesReady.closureCountedCallRunTo` at `ClosureCasesReadyWith.owned` and no tagged and
no shared parameter, whose premises on the tagged and the shared arguments are vacuous
(`keptArguments_false`), without the counts after the return (`ClosureCountedCallRun.of_aboveTo`).
-/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureOwnedBodyReady.closureCountedCallRun
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (keep : Param .impure → Bool) {room : Nat} {closures : Bool}
    (ready :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
        paps ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit room state)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    ClosureCountedCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) code 0 arguments state
      (Source.Model.leave state bodyState) result :=
  .of_aboveTo
    (ClosureCasesReady.closureCountedCallRunTo checkedProgramInput closed refined entries
      applications resultsObjects (fun _ _ _ => True) callee baseContext_eq codePointers keep
      (fun _ => false) (fun _ => false) (ClosureCasesReadyWith.owned ready) entry fits
      (by rw [keptArguments_false typed]; intro _ member; cases member)
      (by rw [keptArguments_false typed]; intro _ member; cases member) (fun _ _ => rfl) nodup
      typed bound execution)

end

end ClosureCasesReady

end CertiLean.CompCert.V318.Concrete.Runtime
