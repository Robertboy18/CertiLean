/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Closure.Allocation
import CertiLean.Simulation.Concrete.Closure.Erased
import CertiLean.Simulation.Concrete.Closure.Fresh

/-!
# The target run of a partial-application let at a located entry

For `let x := pap f ys` at a located entry of a generated function, whose fixed arguments `ys`
are variables or erased (`◾`), `LocatedEntryRelation.exists_papLetRun` gives the run of the
emitted code `x = lean_alloc_closure((void*)f, arity, n); lean_closure_set(x, 0, y₀); …;
lean_closure_set(x, n - 1, yₙ₋₁);` in `Concrete.clightModel` (`PapLetRun`), where an erased `yᵢ`
is `lean_box(0)`, whose lowering is the setup `t = lean_box(0);` into a fresh temporary `t`
(`erasedBoxSetup`): the lowering of the emitted statements, the run of the allocation statement and
the runs of the setters at `Clight1FunctionEntry program runtime`, and, after them, the
generated-function state relation and the closure heap relation in a world that extends
`allocation.extend` for the source state of `pap f ys` followed by the write of its result to `x`,
with the result related to the fresh pointer. The closure stores are tracked in the memory of a
`PapLetMemoryRun` (`PapLetRun.setMemory`), whose blocks the final memory preserves; without erased
arguments the two memories, the lowering states and the worlds coincide
(`PapLetRun.variableSetter`). An erased argument needs the header certificate of `lean_box`,
which no local of the function shadows (`PapLetBoxSetting`).

`LocatedEntryRelation.afterPapLet` advances a located entry through such a run: the
located entry at `next` holds in the lowering state after the setter statements
(`PapLetRun.setterState`), the temporaries after the setters (`PapLetRun.finalTemps`), the world
`PapLetRun.finalAllocation` and the final memory of the run, for the source state after
`x := pap f ys`. It is assembled from the read of `x` (`PapLetRun.capturedRead`) and the captured
reads of the extended scope (`PapLetRun.afterCapturedReads`) at the memory of the closure stores,
the lexical entry (`PapLetRun.afterLexicalEntry`), the lowering of the emitted statements
(`PapLetRun.prefixLowering`) and the `afterPapLet` steps of the entry invariant and the entry
relation. `PapLetRun.targetSteps` runs the lowered statements followed by any statements `rest` to
`rest`, with the temporaries and the memory after the setters; `PapLetRun.nonempty_resources`
makes the run, a source step of the let and a simulation of the code after it into the resources
of an ordinary-let edge of a recursive body simulation.

The hypotheses are bundled in `PapLetSetting` (the program, runtime and header of the let and the
absence of the two runtime names from the function's locals), `PapLetBoxSetting` (the `lean_box`
header for erased arguments) and `PapLetCallee` (the emitted callee `f`, its arity bound and its
code pointer); a `PapLetRun` starts from a `PapLetState`, the source and target states at the
entry of the let.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.ObjectRepresentationReadiness

/-- An entry `entry` of `l.zipIdx.zip m` sits at the position `entry.1.2` of `l` and `m`. -/
theorem getElem?_of_mem_zipIdx_zip {α β : Type} {l : List α} {m : List β}
    {entry : (α × Nat) × β} (member : entry ∈ l.zipIdx.zip m) :
    l[entry.1.2]? = some entry.1.1 ∧ m[entry.1.2]? = some entry.2 := by
  obtain ⟨position, lookup⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_zip_eq_some] at lookup
  obtain ⟨indexLookup, loweredLookup⟩ := lookup
  rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at indexLookup
  obtain ⟨element, elementLookup, entry_eq⟩ := indexLookup
  obtain ⟨⟨first, index⟩, second⟩ := entry
  simp only [Prod.mk.injEq] at entry_eq
  obtain ⟨rfl, rfl⟩ := entry_eq
  simp only [Nat.zero_add]
  exact ⟨elementLookup, loweredLookup⟩

/--
The program-level data of a partial-application let in the generated Clight function `function`,
in the concrete Clight model of `program` for the runtime `runtime`:

* `input`: `program` is the program assembled by `certified`;
* `includes`: `runtime` includes the closure layer (`lean_alloc_closure`, `lean_closure_set`);
* `header`: the declarations of `lean_alloc_closure` and `lean_closure_set` in the header
  `runtimeHeader` of `certified`;
* `compatibility`: the natural-number literals of `directContext` lower to their LP64 Clight
  literals;
* `allocationAbsent`, `setterAbsent`: no parameter or automatic variable of `function` has the
  identifier of `lean_alloc_closure` or of `lean_closure_set`.
-/
structure PapLetSetting
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved boundary
        LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface) (directContext : Direct.Context)
    (function : Clight.Function) : Type where
  input : program.input = certified.program
  includes : ClosureRuntimeLayer.Includes runtime
  header :
    PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
      runtimeHeader
  compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context
  allocationAbsent :
    header.allocationIdentifier ∉ (function.parameters ++ function.variables).map Prod.fst
  setterAbsent :
    header.setterIdentifier ∉ (function.parameters ++ function.variables).map Prod.fst

/--
The setter setting of `setting` at the locals `locals` of an entry `allocation` of `function`:
the program input, the closure layer and the absence of `lean_closure_set` of `setting`, with
`allocation`.
-/
theorem PapLetSetting.setterSetting
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved boundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (setting : PapLetSetting certified program runtime directContext function)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime) function
        locals) :
    CertiLean.CompCert.V318.Concrete.Closure.PapSetterSetting certified program runtime
      setting.header function locals :=
  ⟨setting.input, setting.includes, allocation, setting.setterAbsent⟩

/--
The `lean_box` setting of a partial-application let with an erased fixed argument in the generated
Clight function `function`: the header certificate `header` of `lean_box` in the header
`runtimeHeader`, and the absence of its identifier from the parameters and automatic variables of
`function` (`absent`). `CalleeBodyReadyWith.pap` gives it from the box header of the body profile
and the emitted-function certificate of the callee.
-/
structure PapLetBoxSetting (runtimeHeader : Program.HeaderBoundary) (function : Clight.Function) :
    Type where
  header : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader
  absent : header.boxIdentifier ∉ (function.parameters ++ function.variables).map Prod.fst

/--
The callee `functionName` of a partial-application let, with emitted information `info`, in the
concrete Clight model of `program` for the runtime `runtime`:

* `source`: the emitted C function of `functionName` with its Clight identifier and type;
* `arityFit`: the arity of `functionName` is below `2 ^ 16` (`lean.h` stores the arity and the
  number of fixed arguments of a closure in 16-bit fields);
* `codePointer`: `code functionName` is the pointer to the block of that identifier in the global
  environment of the model.
-/
structure PapLetCallee (program : CheckedProgram) (runtime : Runtime.Interface)
    (directContext : Direct.Context) (code : Name → Value) (functionName : Name)
    (info : Direct.FunctionInfo) : Type where
  source :
    PartialApplicationSourceFunction directContext LP64ClightContext.context
      functionName info
  arityFit : info.signature.params.size < 2 ^ 16
  codePointer :
    ∀ block, (clightModel program runtime).findSymbol source.identifier = some block →
      code functionName = .pointer block Offset.zero

/--
The states at the entry of a partial-application let in a generated function, in the concrete
Clight model of `program` for the runtime `runtime`: the lowering state `loweringState`, the locals
`locals`, the temporaries `temps`, the block world `allocation` and the memory `memory` of the target,
and the source state `sourceState`. At `pairWith`'s `let _x.9 := pap pair x.7`,
`pairWith_papLetRun` takes the state `⟨loweringState, targetLocals, targetTemps, world,
targetMemory, sourceState⟩` of its located entry.
-/
structure PapLetState (program : CheckedProgram) (runtime : Runtime.Interface) : Type where
  loweringState : ToClight.State
  locals : ClightSemantics.LocalEnvironment (clightModel program runtime)
  temps : ClightSemantics.TempEnvironment (clightModel program runtime)
  allocation : BlockAllocation
  memory : Memory.State
  sourceState : CertiLean.Runtime.State

/--
The run in the concrete Clight model of `program` of the emitted code of the partial-application
let `declaration` of `pap functionName arguments` from the lowering state, the locals, the
temporaries and the memory of `state`, with the fresh temporary `fresh` of the LP64 identifier
supply at the lowering state of `state`:

* `destination`, `destinationType`: the generated local of `x`, of type `lean_object *`;
* `lowering`: the emitted statements and the lowering of the allocation statement;
* `loweredArguments`, `setupOf`, `setterState`, `setterLowering`: the setter statements lower from
  `fresh.finalState` to `setterState` (with the locals and the variables of `state`), each to the
  setup `setupOf entry` of its argument followed by the call
  `lean_closure_set(x, i, loweredArguments[i])`; the setups declare no label (`setupLabels`);
* `execution`, `executionTrace`: the run of the allocation statement from `state.memory` to
  `executionMemory`, with arity `info.signature.params.size` and `arguments.size` fixed
  arguments, whose trace is empty;
* `allocationFresh`: its allocator call is `closureAllocationMemory` from `state.memory` for
  `code functionName` and returns the pointer to `state.memory.nextBlock`, and the destination
  block is valid in `state.memory`;
* `setterRuns`: at the function entry `Clight1FunctionEntry program runtime`, the runs of the
  setups and the setter calls from `executionMemory`, with the temporaries after the allocation
  statement, to `finalTemps` and `finalMemory`;
* `targets`, `memoryRun`, `memoryRunBlock`, `memoryRunType`, `memoryRunValue`: the memory run
  (`PapLetMemoryRun`) of the emitted code from `state.memory` to `setMemory` with the stored
  fixed arguments `targets`, whose destination block is `execution.block`, of type
  `lean_object *`, assigned the pointer to `state.memory.nextBlock`; `finalMemory` preserves the
  blocks of `setMemory` (`preservation`);
* `setStateRelation`, `setResultRelation`: in `state.allocation.extend`, the generated-function
  state relation holds at `setMemory` for the source state of
  `state.sourceState.allocateClosure functionName info.signature.params.size values` followed by
  the write of its result to `declaration.fvarId`, and that result is related to the pointer to
  `state.memory.nextBlock`;
* `finalAllocation`, `extension`, `sourceFrontier`: a world that extends `state.allocation.extend`
  with the same source frontier;
* `stateRelation`, `closureRelation`, `resultRelation`: in `finalAllocation`, the state relation
  holds at `finalMemory` for that source state, the closure heap relation holds there for the
  heap of the allocation when it holds at the entry, and the result is related to the pointer to
  `state.memory.nextBlock`;
* `variableSetter`: when no argument is erased, the setups are empty, the lowering ends in
  `fresh.finalState`, the setters leave the temporaries after the allocation statement, and the
  memories and the worlds coincide.
-/
structure PapLetRun (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info)
    (code : Name → Value) (state : PapLetState program runtime) (declaration : LetDecl .impure)
    (arguments : Array (Arg .impure)) (values : List CertiLean.Runtime.Value) : Type where
  destination :
    LetLocal directContext LP64ClightContext.context state.loweringState declaration
  destinationType :
    destination.generatedLocal.binding.type =
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context
  lowering :
    PapLetLowering header destination source arguments
      (LP64ClightContext.freshIdentifierSupply.certificate state.loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
  loweredArguments : List Clight.Expr
  setupOf : (Surface.Expr × Nat) × Clight.Expr → List Clight.Statement
  setupLabels : ∀ entry, (Clight.Statement.makeSeq (setupOf entry)).declaredLabels = []
  setterState : ToClight.State
  setterStateLocals : setterState.locals = state.loweringState.locals
  setterStateVariables : setterState.variables = state.loweringState.variables
  setterLowering :
    (ToClight.lowerStatements LP64ClightContext.context lowering.setterStatements).run
        (LP64ClightContext.freshIdentifierSupply.certificate state.loweringState
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).finalState =
      .ok
        ((lowering.surfaceArguments.zipIdx.zip loweredArguments).map fun entry =>
            .sequence (Clight.Statement.makeSeq (setupOf entry))
              (.call none
                (.variable header.setterIdentifier
                  (PartialApplicationHeaderClight.setterFunctionType LP64ClightContext.context))
                [.variable destination.generatedLocal.binding.identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
                  emittedNatLiteralClightExpr LP64ClightContext.context entry.1.2, entry.2]),
          setterState)
  executionMemory : Memory.State
  execution :
    PapAllocationExecution header destination source info.signature.params.size arguments.size
      state.locals state.temps state.memory executionMemory
  executionTrace : execution.trace = runtime.emptyTrace
  allocationFresh :
    CertiLean.CompCert.V318.Concrete.Closure.PapAllocationFresh execution (code functionName)
  setMemory : Memory.State
  finalTemps : ClightSemantics.TempEnvironment (clightModel program runtime)
  finalMemory : Memory.State
  setterRuns :
    PapSetterRuns header
      (.variable destination.generatedLocal.binding.identifier
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
      setupOf (Laws.Clight1FunctionEntry program runtime) state.locals
      (lowering.surfaceArguments.zipIdx.zip loweredArguments)
      (state.temps.set
        (LP64ClightContext.freshIdentifierSupply.certificate state.loweringState
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
        execution.resultValue)
      executionMemory finalTemps finalMemory
  targets : List Value
  memoryRun :
    PapLetMemoryRun program.composites state.locals code functionName info.signature.params.size
      targets state.memory setMemory
  memoryRunBlock : memoryRun.localBlock = execution.block
  memoryRunType :
    memoryRun.type = RuntimeHeaderClight.objectPointerType LP64ClightContext.context
  memoryRunValue : memoryRun.assignedValue = .pointer state.memory.nextBlock Offset.zero
  preservation : setMemory.PreservesExistingBlocks finalMemory
  setStateRelation :
    GeneratedFunctionStateRelation projectionIds program.composites state.locals
      state.allocation.extend
      ((state.sourceState.allocateClosure functionName info.signature.params.size values).1.write
        declaration.fvarId
        (state.sourceState.allocateClosure functionName info.signature.params.size values).2)
      setMemory
  setResultRelation :
    state.allocation.extend.ValueRelation
      (state.sourceState.allocateClosure functionName info.signature.params.size values).2
      (.pointer state.memory.nextBlock Offset.zero)
  finalAllocation : BlockAllocation
  extension : state.allocation.extend.Extends finalAllocation
  sourceFrontier : finalAllocation.sourceNext = state.allocation.extend.sourceNext
  stateRelation :
    GeneratedFunctionStateRelation projectionIds program.composites state.locals finalAllocation
      ((state.sourceState.allocateClosure functionName info.signature.params.size values).1.write
        declaration.fvarId
        (state.sourceState.allocateClosure functionName info.signature.params.size values).2)
      finalMemory
  closureRelation :
    EmbeddedClosureHeapRelation state.allocation.embedding code state.sourceState.heap
        state.memory →
      EmbeddedClosureHeapRelation finalAllocation.embedding code
      (state.sourceState.allocateClosure functionName info.signature.params.size values).1.heap
      finalMemory
  resultRelation :
    finalAllocation.ValueRelation
      (state.sourceState.allocateClosure functionName info.signature.params.size values).2
      (.pointer state.memory.nextBlock Offset.zero)
  variableSetter :
    Arg.erased ∉ arguments.toList →
      setupOf = (fun _ => []) ∧
        setterState =
          (LP64ClightContext.freshIdentifierSupply.certificate state.loweringState
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).finalState ∧
        finalTemps =
          state.temps.set
            (LP64ClightContext.freshIdentifierSupply.certificate state.loweringState
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
            execution.resultValue ∧
        setMemory = finalMemory ∧ finalAllocation = state.allocation.extend

/-- A PAP run whose actual stored targets are related to the fixed source values.
The base interface remains available unchanged for historical consumers. -/
structure CapturedPapLetRun (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info)
    (code : Name → Value) (state : PapLetState program runtime) (declaration : LetDecl .impure)
    (arguments : Array (Arg .impure)) (values : List CertiLean.Runtime.Value) extends
    PapLetRun program runtime projectionIds header source code state declaration arguments values where
  targetsLength : targets.length = values.length
  targetsRelated : ∀ (index : Nat) sourceValue targetValue,
    values[index]? = some sourceValue → targets[index]? = some targetValue →
      state.allocation.ValueRelation sourceValue targetValue

/-- Every constructed captured run exposes the physical fresh closure at its final
memory, without assuming malloc ownership of earlier source closures. -/
theorem CapturedPapLetRun.freshClosure (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info)
    (code : Name → Value) (state : PapLetState program runtime) (declaration : LetDecl .impure)
    (arguments : Array (Arg .impure)) (values : List CertiLean.Runtime.Value)
    (run : CapturedPapLetRun program runtime projectionIds header source code state declaration
      arguments values)
    (objects : CertiLean.Runtime.allObjectValues values) :
    ClosureBlockRelation run.finalAllocation.embedding code
      (CertiLean.Runtime.HeapObject.initialClosure functionName info.signature.params.size values).header
      functionName info.signature.params.size values run.finalMemory state.memory.nextBlock := by
  have localValid : state.memory.validBlock run.memoryRun.localBlock := by
    rw [run.memoryRunBlock]
    exact run.allocationFresh.destinationValid
  exact (run.memoryRun.freshClosure localValid run.targetsLength run.targetsRelated objects).transport
    (state.allocation.extend_extends.trans run.extension) run.preservation

namespace LocatedEntryRelation

/--
At a located entry of the generated function `function` whose code is `let x := pap f ys; next`
with fixed arguments `ys` that are variables or erased, whose result type is an object type and
whose arguments evaluate to `values` in the source state `sourceState`, the emitted code of the
let has a `PapLetRun` from the entry's lowering state, locals, temporaries and memory, for the
callee `callee.source`. An erased argument needs the `lean_box` setting of `function`
(`boxSetting`).
-/
theorem exists_capturedPapLetRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved boundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {function : Clight.Function} {functionStringTable : ToClight.StringTable}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceJoins : JoinEnv}
    {sourceState : CertiLean.Runtime.State} {declaration : LetDecl .impure}
    {next : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {code : Name → Value} {functionName : Name} {info : Direct.FunctionInfo}
    {arguments : Array (Arg .impure)} {values : List CertiLean.Runtime.Value}
    (setting : PapLetSetting certified program runtime directContext function)
    (callee : PapLetCallee program runtime directContext code functionName info)
    (located :
      LocatedEntryRelation program runtime projectionIds directContext function
        functionStringTable functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (valueShape : declaration.value = .pap functionName arguments)
    (objectResult : Direct.isObjectType declaration.type = true)
    (boxSetting :
      Arg.erased ∈ arguments.toList → Nonempty (PapLetBoxSetting runtimeHeader function))
    (evaluated :
      EvalArgs (CertiLean.Runtime.model primitives) sourceState arguments.toList values)
    (sourceTyped : SourceStateTyped directContext sourceState) :
    Nonempty
      (CapturedPapLetRun program runtime projectionIds setting.header callee.source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values) := by
  have notTail : Direct.isTailCall directContext (.let declaration next) = false := by
    cases next <;> simp [Direct.isTailCall, valueShape]
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  -- The arity of the callee and the number of fixed arguments.
  have letReady := CertiLean.CodeReady.letDecl_value lexicalEntry.ready
  rw [valueShape] at letReady
  obtain ⟨arity, arityLookup, countBelow⟩ := CertiLean.LetReady.partial_application_arity letReady
  obtain ⟨coveredInfo, coveredEmission, coveredArity, -⟩ :=
    lexicalEntry.globalsCovered.requireFunction_exists arityLookup
  have coveredInfo_eq : coveredInfo = info :=
    Except.ok.inj (coveredEmission.symm.trans callee.source.requireFunctionEmission)
  subst coveredInfo_eq
  have countFit : arguments.size < coveredInfo.signature.params.size := by
    rw [coveredArity]; exact countBelow
  have binderFresh : lexicalEntry.scope.Fresh declaration.fvarId := by
    cases lexicalEntry.ready with
    | letDecl _ fresh _ => exact fresh
  -- The final-program occurrence of the callee and the absence of its identifier from the locals.
  rcases lexicalEntry.partialApplicationsReady with ⟨partialApplicationsReady⟩
  have callable :
      PartialApplicationReadiness.CallableAtEveryMemory (clightModel program runtime)
        directContext LP64ClightContext.context functionName := by
    cases partialApplicationsReady with
    | letDecl valueReady _ =>
        rw [valueShape] at valueReady
        exact valueReady
  obtain ⟨callableInfo, callableEmission, occurrences⟩ := callable
  have callableInfo_eq : callableInfo = coveredInfo :=
    Except.ok.inj (callableEmission.symm.trans callee.source.requireFunctionEmission)
  subst callableInfo_eq
  let occurrence := occurrences targetMemory callee.source
  rcases located.entry.invariant.partialApplicationLocalsReady.current with ⟨localsReady⟩
  have localCallable :
      PartialApplicationLocalReadiness.CallableEntry directContext
        LP64ClightContext.context function functionName := by
    cases localsReady with
    | letDecl valueReady _ =>
        rw [valueShape] at valueReady
        exact valueReady
  obtain ⟨localInfo, localEmission, localIdentifier, localResolution, localAbsent⟩ :=
    localCallable
  have localInfo_eq : localInfo = callableInfo :=
    Except.ok.inj (localEmission.symm.trans callee.source.requireFunctionEmission)
  subst localInfo_eq
  have localIdentifier_eq : localIdentifier = callee.source.identifier :=
    Option.some.inj (localResolution.symm.trans callee.source.identifierResolution)
  have functionAbsent :
      callee.source.identifier ∉ (function.parameters ++ function.variables).map Prod.fst := by
    rw [← localIdentifier_eq]; exact localAbsent
  -- The destination and the lowering.
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨destinationBlock, destinationLookup⟩ := located.letTargetLookup destination
  have destinationSurfaceType :
      destination.destinationSurfaceType = .leanObjectPointer :=
    Except.ok.inj
      (destination.typeEmission.symm.trans
        (Direct.ofImpureType_of_isObjectType declaration.type objectResult))
  have destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context := by
    have translatedObject :
        ToClight.ofType LP64ClightContext.context destination.destinationSurfaceType =
          .ok (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) := by
      rw [destinationSurfaceType]
      exact RuntimeHeaderClight.ofType_leanObjectPointer LP64ClightContext.context
    exact Except.ok.inj (destination.generatedLocal.typeTranslation.symm.trans translatedObject)
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate loweringState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  obtain ⟨surfacePrefix, _, prefixEmission, _, _⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  rcases PapLetLowering.ofEmission setting.compatibility setting.header destination callee.source
      valueShape prefixEmission fresh with ⟨lowering⟩
  -- The run of the allocation statement.
  have arityFit : localInfo.signature.params.size < UInt32.size := by
    have := callee.arityFit
    simp only [UInt32.size]; omega
  obtain ⟨allocatedMemory, executionMemory, execution, allocated, callMemory, result, trace⟩ :=
    CertiLean.CompCert.V318.Concrete.Closure.exists_papAllocationExecution certified program
      setting.input setting.includes setting.header (temps := targetTemps)
      located.entry.invariant.localEntry.functionAllocation setting.allocationAbsent
      located.entry.invariant.state.callerLocals occurrence functionAbsent
      (by omega) countFit arityFit destinationType destinationLookup
  have codePointer :
      code functionName = .pointer occurrence.resolution.block Offset.zero :=
    callee.codePointer _ occurrence.resolution.symbol
  have codeAllocated :
      closureAllocationMemory targetMemory (code functionName) localInfo.signature.params.size
          arguments.size =
        some allocatedMemory := by
    rw [codePointer]; exact allocated
  -- The reads of the arguments.
  have objectsReady : Nonempty (ObjectArgumentsReady directContext arguments.toList) := by
    have ready := lexicalEntry.objectRepresentationsReady.letDecl_value
    simp only [ObjectRepresentationReadiness.LetReady, valueShape] at ready
    exact ready
  rcases objectsReady with ⟨objectsReady⟩
  have objects : CertiLean.Runtime.allObjectValues values :=
    sourceTyped.allObjectValues_of_evalArgs objectsReady evaluated
  let reads :=
    lexicalEntry.capturedReads.argReads evaluated letReady.2
  have valuesLength : values.length = arguments.size :=
    (EvalArgs.length_eq evaluated).trans Array.length_toList
  have allocationFresh :
      CertiLean.CompCert.V318.Concrete.Closure.PapAllocationFresh execution
        (code functionName) :=
    ⟨by rw [callMemory]; exact codeAllocated, result,
      located.entry.invariant.state.callerLocals.blockValid execution.localLookup⟩
  -- The block of a variable argument is valid and not the destination block.
  have variableBlock :
      ∀ (index : Nat) argumentId name (binding : ToClight.LocalBinding) block,
        arguments.toList[index]? = some (.fvar argumentId) →
        directContext.local argumentId = .ok (.local name .leanObjectPointer) →
        ToClight.findLocal? name loweringState.locals = some binding →
        targetLocals binding.identifier =
          some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) →
        targetMemory.validBlock block ∧ block ≠ execution.block := by
    intro index argumentId name binding block argumentLookup argumentEmission bindingLookup
      localLookup
    have inScope : lexicalEntry.scope.variables argumentId :=
      CertiLean.Every.of_mem (predicate := CertiLean.ArgReady lexicalEntry.scope)
        letReady.2 (List.mem_of_getElem? argumentLookup)
    have argumentUsed : lexicalEntry.scope.used argumentId :=
      lexicalEntry.variableNamesAccounted argumentId inScope
    have argument_ne : argumentId ≠ declaration.fvarId := by
      intro identifier_eq
      subst identifier_eq
      exact (binderFresh.name_ne argumentUsed) rfl
    have emittedNamesDistinct : Direct.binderName declaration.binderName ≠ name :=
      located.entry.invariant.localEntry.localNamesInjective destination.localEmission
        argumentEmission (Ne.symm argument_ne)
    have identifiersDistinct :
        destination.generatedLocal.binding.identifier ≠ binding.identifier :=
      ToClight.Context.SourceIdentifiersInjective.identifiers_ne
        LP64ClightContext.sourceIdentifiersInjective emittedNamesDistinct
        (located.entry.invariant.localEntry.loweringIdentifiers
          destination.generatedLocal.resolves)
        (located.entry.invariant.localEntry.loweringIdentifiers bindingLookup)
    refine ⟨located.entry.invariant.state.callerLocals.blockValid localLookup, ?_⟩
    intro blocks_eq
    exact identifiersDistinct
      (located.entry.invariant.localEntry.localBlocksInjective execution.localLookup localLookup
        blocks_eq.symm)
  by_cases erasedMember : Arg.erased ∈ arguments.toList
  · -- An erased argument: the setters run after the box calls of their setups.
    obtain ⟨box⟩ := boxSetting erasedMember
    obtain ⟨zeroExpression, zeroEmission⟩ :
        ∃ zeroExpression : Surface.Expr,
          Direct.natLiteral directContext 0 = .ok zeroExpression := by
      refine ⟨.integer 0 .none (.int .signed), ?_⟩
      unfold Direct.natLiteral Direct.integerLiteral
      rw [setting.compatibility.target_eq]
      rfl
    obtain ⟨surfaceArguments, targetValues, argumentsEmission, targetLength, entries, relatedAt⟩ :=
      AllocationRemainingFVarReads.papSetterArguments_of_erased (loweringState := loweringState)
        zeroEmission objectsReady
        (fun index lookup => EvalArgs.getElem?_erased evaluated index lookup) reads
    have surfaceArguments_eq : surfaceArguments = lowering.surfaceArguments :=
      Except.ok.inj (argumentsEmission.symm.trans lowering.argumentsEmission)
    subst surfaceArguments_eq
    have surfaceLength : lowering.surfaceArguments.length = arguments.size := by
      rw [Readiness.mapM_ok_length argumentsEmission, Array.length_toList]
    -- The lowering of the setter statements.
    obtain ⟨loweredArguments, setterState, loweredLength, setterLocals, setterVariables, -,
        argumentsLowering, loweredEntries⟩ :=
      papSetterLowering_of_erased setting.compatibility box.header zeroEmission targetLength
        entries (LetLocal.lowerPapSetterTarget_of_locals destination destinationType)
        (state := fresh.finalState) rfl
    have snoc :
        ∀ (front : List Clight.Statement) (last : Clight.Statement),
          Clight.Statement.makeSeq (front ++ [last]) =
            .sequence (Clight.Statement.makeSeq front) last :=
      fun front last => makeSeqFrom_append .skip front [last]
    have setterLowering :=
      lowering.setterLowering_of_erased setting.compatibility box.header (by omega)
        argumentsLowering
    simp only [snoc] at setterLowering
    -- The runs of the setters.
    have boxTarget :
        ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
          (memory : Memory.State),
          Clight1.BoxCallExecution.ResolvedTarget (clightModel program runtime) targetLocals temps
            memory LP64ClightContext.context box.header :=
      fun temps memory =>
        Clight1.BoxCallExecution.resolvedTarget (temps := temps) certified
          box.header (setting.input ▸ Laws.globalEnvironment program runtime memory)
          (Laws.functionClassification program runtime)
          (located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent box.absent))
    have variableFacts :
        ∀ (index : Nat) argumentId name (binding : ToClight.LocalBinding) block targetValue,
          arguments.toList[index]? = some (.fvar argumentId) →
          directContext.local argumentId = .ok (.local name .leanObjectPointer) →
          ToClight.findLocal? name loweringState.locals = some binding →
          targetLocals binding.identifier =
            some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) →
          targetValues[index]? = some targetValue →
            ((∃ pointerBlock offset, targetValue = .pointer pointerBlock offset) ∨
                ∃ bits, targetValue = .long bits) ∧
              targetMemory.validBlock block ∧ block ≠ execution.block := by
      intro index argumentId name binding block targetValue argumentLookup argumentEmission
        bindingLookup localLookup targetLookup
      have position : index < values.length := by
        have bound := (List.getElem?_eq_some_iff.mp argumentLookup).1
        rw [Array.length_toList] at bound
        omega
      have sourceLookup : values[index]? = some values[index] :=
        List.getElem?_eq_getElem position
      have related := relatedAt index _ targetValue sourceLookup targetLookup
      have object : values[index].IsObject := objects _ (List.mem_of_getElem? sourceLookup)
      exact ⟨related.pointer_or_long_of_isObject object,
        variableBlock index argumentId name binding block argumentLookup argumentEmission
          bindingLookup localLookup⟩
    obtain ⟨setMemory, finalTemps, finalMemory, set, preservation, ⟨setterRuns⟩⟩ :=
      exists_papSetterRuns_of_erased_of_papAllocationExecution
        (setting.setterSetting located.entry.invariant.localEntry.functionAllocation)
        (temps := targetTemps.set fresh.identifier execution.resultValue)
        execution allocationFresh destinationType
        (by have := callee.arityFit; omega) (by omega) (by omega) targetLength box.header
        boxTarget loweredEntries variableFacts
    -- The relations after the run.
    let run :=
      PapLetMemoryRun.ofPapAllocationExecution execution (by omega) codePointer codeAllocated
        callMemory result destinationType set
    obtain ⟨setStateRelation, -, setResultRelation⟩ :=
      stateRelation_of_papLetMemoryRun located.entry.invariant.state run
        (by omega) (by omega) relatedAt objects declaration.fvarId
    obtain ⟨finalAllocation, extension, sourceFrontier, stateRelation, closureRelation,
        resultRelation⟩ :=
      stateRelation_of_papLetMemoryRun_of_preserves located.entry.invariant.state run
        (by omega) (by omega) relatedAt objects declaration.fvarId preservation
    exact ⟨{
      destination := destination
      destinationType := destinationType
      lowering := lowering
      loweredArguments := loweredArguments
      setupOf := erasedBoxSetup box.header
      setupLabels := fun entry => by
        rcases entry with ⟨_, lowered⟩
        cases lowered <;> rfl
      setterState := setterState
      setterStateLocals := setterLocals
      setterStateVariables := setterVariables
      setterLowering := setterLowering
      executionMemory := executionMemory
      execution := execution
      executionTrace := trace
      allocationFresh := allocationFresh
      setMemory := setMemory
      finalTemps := finalTemps
      finalMemory := finalMemory
      setterRuns := setterRuns
      targets := targetValues
      targetsLength := by omega
      targetsRelated := relatedAt
      memoryRun := run
      memoryRunBlock := rfl
      memoryRunType := rfl
      memoryRunValue := rfl
      preservation := preservation
      setStateRelation := setStateRelation
      setResultRelation := setResultRelation
      finalAllocation := finalAllocation
      extension := extension
      sourceFrontier := sourceFrontier
      stateRelation := stateRelation
      closureRelation := closureRelation
      resultRelation := resultRelation
      variableSetter := fun variables => absurd erasedMember variables }⟩
  · -- Variable arguments: the setters run without setup.
    obtain ⟨surfaceArguments, loweredArguments, targetValues, argumentsEmission, loweredLength,
        targetLength, loweringAt, readsAt, relatedAt⟩ :=
      AllocationRemainingFVarReads.papSetterArguments (loweringState := loweringState)
        (laterState := fresh.finalState) rfl objectsReady
        erasedMember reads
    have surfaceArguments_eq : surfaceArguments = lowering.surfaceArguments :=
      Except.ok.inj (argumentsEmission.symm.trans lowering.argumentsEmission)
    subst surfaceArguments_eq
    have surfaceLength : lowering.surfaceArguments.length = arguments.size := by
      rw [Readiness.mapM_ok_length argumentsEmission, Array.length_toList]
    -- The lowering of the setter statements.
    have setterLowering :=
      lowering.setterLowering setting.compatibility destinationType
        (loweredArguments := loweredArguments) (by omega)
        (fun entry member => by
          obtain ⟨surfaceLookup, loweredLookup⟩ := getElem?_of_mem_zipIdx_zip member
          exact loweringAt entry.1.2 entry.1.1 entry.2 surfaceLookup loweredLookup)
    -- The runs of the setters.
    have arguments_spec :
        ∀ entry value,
          (entry, value) ∈
              (lowering.surfaceArguments.zipIdx.zip loweredArguments).zip targetValues →
            ((∃ pointerBlock offset, value = .pointer pointerBlock offset) ∨
                ∃ bits, value = .long bits) ∧
              ((∃ identifier block,
                  entry.2 =
                      .variable identifier
                        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                    targetLocals identifier =
                      some (block,
                        RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                    targetMemory.validBlock block ∧
                    block ≠ execution.block ∧
                    Memory.dereferenceLocation
                        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
                        targetMemory block Offset.zero .full =
                      some value) ∨
                ∃ identifier,
                  entry.2 =
                      .tempVariable identifier
                        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                    (targetTemps.set fresh.identifier execution.resultValue) identifier =
                      some value) := by
      intro entry value member
      obtain ⟨-, loweredLookup, targetLookup⟩ := getElem?_of_mem_zipIdx_zip_zip member
      obtain ⟨argumentId, name, binding, block, argumentLookup, argumentEmission, bindingLookup,
          lowered_eq, localLookup, dereference⟩ :=
        readsAt entry.1.2 entry.2 value loweredLookup targetLookup
      have position : entry.1.2 < values.length := by
        have bound := (List.getElem?_eq_some_iff.mp argumentLookup).1
        rw [Array.length_toList] at bound
        omega
      have sourceLookup : values[entry.1.2]? = some values[entry.1.2] :=
        List.getElem?_eq_getElem position
      have related := relatedAt entry.1.2 _ value sourceLookup targetLookup
      have object : values[entry.1.2].IsObject :=
        objects _ (List.mem_of_getElem? sourceLookup)
      obtain ⟨valid, different⟩ :=
        variableBlock entry.1.2 argumentId name binding block argumentLookup argumentEmission
          bindingLookup localLookup
      exact ⟨related.pointer_or_long_of_isObject object,
        .inl ⟨binding.identifier, block, lowered_eq, localLookup, valid, different, dereference⟩⟩
    obtain ⟨finalMemory, set, setterRuns⟩ :=
      CertiLean.CompCert.V318.Concrete.Closure.exists_papSetterRuns_of_papAllocationExecution
        (setting.setterSetting located.entry.invariant.localEntry.functionAllocation)
        (temps := targetTemps.set fresh.identifier execution.resultValue)
        (surfaceArguments := lowering.surfaceArguments) (loweredArguments := loweredArguments)
        (values := targetValues) execution allocationFresh destinationType
        (by have := callee.arityFit; omega) (by omega) (by omega) targetLength arguments_spec
    -- The relations after the run.
    let run :=
      PapLetMemoryRun.ofPapAllocationExecution execution (by omega) codePointer codeAllocated
        callMemory result destinationType set
    obtain ⟨stateRelation, closureRelation, resultRelation⟩ :=
      stateRelation_of_papLetMemoryRun located.entry.invariant.state run
        (by omega) (by omega) relatedAt objects declaration.fvarId
    exact ⟨{
      destination := destination
      destinationType := destinationType
      lowering := lowering
      loweredArguments := loweredArguments
      setupOf := fun _ => []
      setupLabels := fun _ => rfl
      setterState := fresh.finalState
      setterStateLocals := rfl
      setterStateVariables := rfl
      setterLowering := setterLowering
      executionMemory := executionMemory
      execution := execution
      executionTrace := trace
      allocationFresh := allocationFresh
      setMemory := finalMemory
      finalTemps := targetTemps.set fresh.identifier execution.resultValue
      finalMemory := finalMemory
      setterRuns := Classical.choice (setterRuns (Laws.Clight1FunctionEntry program runtime))
      targets := targetValues
      targetsLength := by omega
      targetsRelated := relatedAt
      memoryRun := run
      memoryRunBlock := rfl
      memoryRunType := rfl
      memoryRunValue := rfl
      preservation := Memory.State.PreservesExistingBlocks.refl _
      setStateRelation := stateRelation
      setResultRelation := resultRelation
      finalAllocation := allocation.extend
      extension := BlockAllocation.Extends.refl _
      sourceFrontier := rfl
      stateRelation := stateRelation
      closureRelation := closureRelation
      resultRelation := resultRelation
      variableSetter := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩ }⟩

/-- The original PAP-run interface, obtained by forgetting the capture witnesses. -/
theorem exists_papLetRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved boundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {function : Clight.Function} {functionStringTable : ToClight.StringTable}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceJoins : JoinEnv}
    {sourceState : CertiLean.Runtime.State} {declaration : LetDecl .impure}
    {next : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {code : Name → Value} {functionName : Name} {info : Direct.FunctionInfo}
    {arguments : Array (Arg .impure)} {values : List CertiLean.Runtime.Value}
    (setting : PapLetSetting certified program runtime directContext function)
    (callee : PapLetCallee program runtime directContext code functionName info)
    (located :
      LocatedEntryRelation program runtime projectionIds directContext function
        functionStringTable functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (valueShape : declaration.value = .pap functionName arguments)
    (objectResult : Direct.isObjectType declaration.type = true)
    (boxSetting :
      Arg.erased ∈ arguments.toList → Nonempty (PapLetBoxSetting runtimeHeader function))
    (evaluated :
      EvalArgs (CertiLean.Runtime.model primitives) sourceState arguments.toList values)
    (sourceTyped : SourceStateTyped directContext sourceState) :
    Nonempty
      (PapLetRun program runtime projectionIds setting.header callee.source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values) := by
  obtain ⟨run⟩ := exists_capturedPapLetRun setting callee located valueShape objectResult
    boxSetting evaluated sourceTyped
  exact ⟨run.toPapLetRun⟩

end LocatedEntryRelation


namespace PapLetRun

/--
After the run `run` of a partial-application let whose destination block is valid in
`targetMemory`, the source variable `x` of the let has a captured read in the lowering state and the
temporaries after the allocation statement, in `allocation.extend` and at the memory
`run.setMemory` of the closure stores: its generated local holds the pointer to
`targetMemory.nextBlock`, related to the result of the source allocation.
-/
noncomputable def capturedRead
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : CertiLean.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List CertiLean.Runtime.Value}
    (run :
      PapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values)
    (blockValid : targetMemory.validBlock run.execution.block) :
    AllocationCapturedLocalRead program runtime directContext
      (LP64ClightContext.freshIdentifierSupply.certificate loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).finalState
      targetLocals
      (targetTemps.set
        (LP64ClightContext.freshIdentifierSupply.certificate loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
        run.execution.resultValue)
      allocation.extend run.setMemory declaration.fvarId
      (sourceState.allocateClosure functionName info.signature.params.size values).2 :=
  let rebased :=
    LetLocal.rebaseAfterFreshTemporary
      (LP64ClightContext.freshIdentifierSupply.certificate loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
      run.destination
  have lookup :
      targetLocals run.destination.generatedLocal.binding.identifier =
        some (run.execution.block,
          RuntimeHeaderClight.objectPointerType LP64ClightContext.context) := by
    have lookup := run.execution.localLookup
    rw [run.destinationType] at lookup
    exact lookup
  have assigned :
      Memory.assign program.composites
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        run.memoryRun.allocatedMemory run.execution.block Offset.zero .full
        (.pointer targetMemory.nextBlock Offset.zero) run.memoryRun.assignedMemory := by
    have assigned := run.memoryRun.assigned
    rw [run.memoryRunType, run.memoryRunBlock, run.memoryRunValue] at assigned
    exact assigned
  have variableRead :=
    Closure.evalLocal_of_assign_of_closureSetMemory
      (temps := (targetTemps.set
        (LP64ClightContext.freshIdentifierSupply.certificate loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
        run.execution.resultValue))
      lookup assigned (targetMemory.validBlock_ne_nextBlock _ blockValid) run.memoryRun.set
  { sourceName := Direct.binderName declaration.binderName
    sourceSurfaceType := rebased.destinationSurfaceType
    sourceBinding := rebased.generatedLocal.binding
    readBlock := run.execution.block
    targetValue := .pointer targetMemory.nextBlock Offset.zero
    argumentEmission := rebased.localEmission
    sourceBindingLookup := rebased.generatedLocal.resolves
    sourceTypeTranslation := rebased.generatedLocal.typeTranslation
    sourceKind := rebased.generatedLocal.kind
    sourceLocalLookup := run.execution.localLookup
    valueRelated := run.setResultRelation
    targetObjectCasted := fun _ memory => by
      change (clightModel program runtime).cast _ run.destination.generatedLocal.binding.type
        run.destination.generatedLocal.binding.type memory = _
      rw [run.destinationType]
      exact Closure.cast_objectPointer_self (Or.inl ⟨_, _, rfl⟩)
    evaluation := by
      change ClightSemantics.EvalExpr _ _ _ _
        (ToClight.decayArray (ToClight.localExpr run.destination.generatedLocal.binding)) _
      simpa [ToClight.localExpr, run.destination.generatedLocal.kind, ToClight.decayArray,
        Clight.Expr.typeOf, run.destinationType, RuntimeHeaderClight.objectPointerType,
        InitializationHeaderClight.objectPointerType, GeneratedMain.objectPointerType,
        ToClight.pointerType] using variableRead }

/--
After the run `run` of a partial-application let, the captured reads of a lexical scope `scope`
in which `x` is fresh, at `targetMemory` and for `sourceState`, give the captured reads of
`scope.addVariable x` in the lowering state and the temporaries after the allocation statement,
in `allocation.extend` and at `run.setMemory`, for the source state after `x := pap f ys`. The other
hypotheses are the facts of a located entry that keep the generated locals apart: the scope's
variable names are used, the lowering state agrees with the context's source identifiers, the
emitted local names and the local blocks are injective, and the locals are allocated in
`targetMemory`.
-/
noncomputable def afterCapturedReads
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : CertiLean.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List CertiLean.Runtime.Value}
    (run :
      PapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values)
    (scope : Scope)
    (binderFresh : scope.Fresh declaration.fvarId)
    (variableNamesAccounted : VariableNamesAccounted scope)
    (loweringIdentifiers : loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective : LocalNamesInjective directContext)
    (localBlocksInjective : targetLocals.BlocksInjective)
    (locals : Memory.LocalAllocationInvariant program.composites targetLocals targetMemory)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope loweringState
        targetLocals targetTemps allocation targetMemory sourceState) :
    ScopedCapturedReadBoundary program runtime directContext
      (scope.addVariable declaration.fvarId)
      (LP64ClightContext.freshIdentifierSupply.certificate loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).finalState
      targetLocals
      (targetTemps.set
        (LP64ClightContext.freshIdentifierSupply.certificate loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
        run.execution.resultValue)
      allocation.extend run.setMemory
      ((sourceState.allocateClosure functionName info.signature.params.size values).1.write
        declaration.fvarId
        (sourceState.allocateClosure functionName info.signature.params.size values).2) :=
  let assignedReads :=
    reads.afterPapLetMemoryRun
      (finalTemps := (targetTemps.set
        (LP64ClightContext.freshIdentifierSupply.certificate loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
        run.execution.resultValue))
      locals run.memoryRun
      (fun {fvarId _} inScope sourceRead => by
        let oldRead := reads.capture inScope sourceRead
        have argumentUsed : scope.used fvarId := variableNamesAccounted fvarId inScope
        have argument_ne : fvarId ≠ declaration.fvarId := by
          intro identifier_eq
          subst identifier_eq
          exact (binderFresh.name_ne argumentUsed) rfl
        have emittedNamesDistinct :
            Direct.binderName declaration.binderName ≠ oldRead.sourceName :=
          localNamesInjective run.destination.localEmission oldRead.argumentEmission
            (Ne.symm argument_ne)
        have identifiersDistinct :
            run.destination.generatedLocal.binding.identifier ≠
              oldRead.sourceBinding.identifier :=
          ToClight.Context.SourceIdentifiersInjective.identifiers_ne
            LP64ClightContext.sourceIdentifiersInjective emittedNamesDistinct
            (loweringIdentifiers run.destination.generatedLocal.resolves)
            (loweringIdentifiers oldRead.sourceBindingLookup)
        rw [run.memoryRunBlock]
        intro blocks_eq
        exact identifiersDistinct
          (localBlocksInjective run.execution.localLookup oldRead.sourceLocalLookup blocks_eq))
  let rebasedReads :=
    assignedReads.rebaseLoweringStatePreserving
      (finalLoweringState := (LP64ClightContext.freshIdentifierSupply.certificate loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).finalState)
      (by
        intro name binding resolution
        simpa [ToClight.FreshTemporaryCertificate.finalState] using resolution)
  { capture := by
      intro argumentId argumentValue inScope sourceRead
      change argumentId = declaration.fvarId ∨ scope.variables argumentId at inScope
      by_cases identifier_eq : argumentId = declaration.fvarId
      · subst argumentId
        have argumentValue_eq :
            argumentValue =
              (sourceState.allocateClosure functionName info.signature.params.size values).2 :=
          Option.some.inj (by
            simpa [CertiLean.Runtime.State.write, CertiLean.Runtime.State.read] using
              sourceRead.symm)
        subst argumentValue
        exact run.capturedRead (locals.blockValid run.execution.localLookup)
      · have previouslyInScope : scope.variables argumentId := inScope.resolve_left identifier_eq
        have name_ne : argumentId.name ≠ declaration.fvarId.name :=
          binderFresh.name_ne (variableNamesAccounted argumentId previouslyInScope)
        rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ name_ne] at sourceRead
        exact rebasedReads.capture previouslyInScope sourceRead }

/--
After the run `run` of a partial-application let `let x := pap f ys; next`, a lexical entry at the
let, whose lowering state agrees with the context's source identifiers, whose emitted local names
and local blocks are injective and whose locals are allocated in `targetMemory`, gives the lexical
entry at `next` in the lowering state `run.setterState` after the setter statements, the
temporaries `run.finalTemps`, the world `run.finalAllocation` and the memory `run.finalMemory`
after the setters, for the source state after `x := pap f ys`: the reads of
`PapLetRun.afterCapturedReads` carry over from the memory of the closure stores.
-/
theorem afterLexicalEntry
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : CertiLean.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List CertiLean.Runtime.Value}
    {functionReturnType : Clight.CType} {sourceJoins : JoinEnv} {next : Code .impure}
    {root : Option LexicalRoot}
    (run :
      PapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values)
    (entry :
      AllocationLexicalEntry program runtime directContext functionReturnType loweringState
        targetLocals targetTemps allocation targetMemory sourceJoins sourceState (.let declaration next)
        root)
    (loweringIdentifiers : loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective : LocalNamesInjective directContext)
    (localBlocksInjective : targetLocals.BlocksInjective)
    (locals : Memory.LocalAllocationInvariant program.composites targetLocals targetMemory) :
    Nonempty
      (AllocationLexicalEntry program runtime directContext functionReturnType
        run.setterState targetLocals run.finalTemps run.finalAllocation run.finalMemory
        sourceJoins
        ((sourceState.allocateClosure functionName info.signature.params.size values).1.write
        declaration.fvarId
        (sourceState.allocateClosure functionName info.signature.params.size values).2)
        next root) := by
  have binderFresh : entry.scope.Fresh declaration.fvarId := by
    cases entry.ready with
    | letDecl _ fresh _ => exact fresh
  exact
    entry.letNext run.setterStateLocals
      (run.destination.rebaseLoweringState
        (by intro name binding resolution; rw [run.setterStateLocals]; exact resolution)
        (by intro item membership; rw [run.setterStateVariables]; exact membership))
      (((run.afterCapturedReads entry.scope binderFresh entry.variableNamesAccounted
          loweringIdentifiers localNamesInjective localBlocksInjective locals
          entry.capturedReads).transport run.setStateRelation.callerLocals run.extension
          run.preservation).rebaseLoweringStatePreserving
        (by intro name binding resolution; rw [run.setterStateLocals]; exact resolution))

end PapLetRun

namespace AllocationEntryInvariant

/--
After the run `run` of a partial-application let `let x := pap f ys; next`, the entry invariant at
the let gives the entry invariant at `next` in the lowering state after the setter statements, the
temporaries, the world and the memory after the setters, for the source state after
`x := pap f ys`.
-/
theorem afterPapLet
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : CertiLean.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List CertiLean.Runtime.Value}
    {function : Clight.Function} {sourceJoins : JoinEnv} {next : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryInvariant program runtime projectionIds directContext function
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.let declaration next) root)
    (run :
      PapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values) :
    AllocationEntryInvariant program runtime projectionIds directContext function
      run.setterState targetLocals run.finalTemps run.finalAllocation run.finalMemory
      sourceJoins
      ((sourceState.allocateClosure functionName info.signature.params.size values).1.write
        declaration.fvarId
        (sourceState.allocateClosure functionName info.signature.params.size values).2)
      next root := by
  rcases entry.lexicalEntry with ⟨lexicalEntry⟩
  exact
    entry.afterTargetStep run.setterStateLocals run.stateRelation
      (run.afterLexicalEntry lexicalEntry entry.localEntry.loweringIdentifiers
        entry.localEntry.localNamesInjective entry.localEntry.localBlocksInjective
        entry.state.callerLocals)
      entry.returnsReady.letDecl_next
      (entry.partialApplicationLocalsReady.mapCurrent (fun ⟨ready⟩ => ⟨ready.letDecl_next⟩))

end AllocationEntryInvariant

/-- The emitted statements of a partial-application let lower, from the lowering state of its
`PapLetRun`, to the allocation statement followed by the setups and the setter calls, ending in the
lowering state `run.setterState` after the setter statements. -/
theorem PapLetRun.prefixLowering
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : CertiLean.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List CertiLean.Runtime.Value}
    (run :
      PapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values) :
    (ToClight.lowerStatements LP64ClightContext.context
        (papAllocationSurfaceStatement run.destination source.surfaceFunction
            run.lowering.arityExpression run.lowering.countExpression ::
          run.lowering.setterStatements)).run loweringState =
      .ok
        (papAllocationClightStatement header run.destination source info.signature.params.size
            arguments.size (LP64ClightContext.freshIdentifierSupply.certificate loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) ::
          (run.lowering.surfaceArguments.zipIdx.zip run.loweredArguments).map fun entry =>
            .sequence (Clight.Statement.makeSeq (run.setupOf entry))
              (.call none
                (.variable header.setterIdentifier
                  (PartialApplicationHeaderClight.setterFunctionType LP64ClightContext.context))
                [.variable run.destination.generatedLocal.binding.identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
                  emittedNatLiteralClightExpr LP64ClightContext.context entry.1.2, entry.2]),
          run.setterState) :=
  ToClight.lowerStatements_cons LP64ClightContext.context _ _ loweringState _ _ _ _
    run.lowering.statementLowering run.setterLowering

namespace AllocationEntryRelation

/--
After the run `run` of the partial-application let `let x := pap f ys; next` (`valueShape`), the
entry relation at the let gives the entry relation at `next` in the lowering state after the setter
statements, the temporaries, the world and the memory after the setters, for the source state after
`x := pap f ys`.
-/
theorem afterPapLet
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : CertiLean.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List CertiLean.Runtime.Value}
    {function : Clight.Function} {sourceJoins : JoinEnv} {next : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext function
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.let declaration next) root)
    (run :
      PapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values)
    (valueShape : declaration.value = .pap functionName arguments) :
    AllocationEntryRelation program runtime projectionIds directContext function
      run.setterState targetLocals run.finalTemps run.finalAllocation run.finalMemory
      sourceJoins
      ((sourceState.allocateClosure functionName info.signature.params.size values).1.write
        declaration.fvarId
        (sourceState.allocateClosure functionName info.signature.params.size values).2)
      next root := by
  have notTail : Direct.isTailCall directContext (.let declaration next) = false := by
    cases next <;> simp [Direct.isTailCall, valueShape]
  exact entry.afterLetPrefix notTail run.lowering.prefixEmission run.prefixLowering
    (fun lookup => by rw [run.setterStateLocals]; exact lookup)
    (fun member => by rw [run.setterStateVariables]; exact member)
    (entry.invariant.afterPapLet run)

end AllocationEntryRelation

namespace LocatedEntryRelation

/--
After the run `run` of the partial-application let `let x := pap f ys; next` (`valueShape`), the
located entry at the let, with Clight tail `clightTail`, gives the located entry at `next`, with
the same tail, in the lowering state after the setter statements, the temporaries, the world and
the memory after the setters, for the source state after `x := pap f ys`.
-/
theorem afterPapLet
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : CertiLean.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List CertiLean.Runtime.Value}
    {function : Clight.Function} {functionStringTable : ToClight.StringTable}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {next : Code .impure} {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds directContext function
        functionStringTable functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (run :
      PapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values)
    (valueShape : declaration.value = .pap functionName arguments) :
    LocatedEntryRelation program runtime projectionIds directContext function
      functionStringTable functionContinuation
      run.setterState targetLocals run.finalTemps run.finalAllocation run.finalMemory
      sourceJoins
      ((sourceState.allocateClosure functionName info.signature.params.size values).1.write
        declaration.fvarId
        (sourceState.allocateClosure functionName info.signature.params.size values).2)
      next clightTail root := by
  have notTail : Direct.isTailCall directContext (.let declaration next) = false := by
    cases next <;> simp [Direct.isTailCall, valueShape]
  have mapLabelsEmpty :
      ∀ {α : Type} (f : α → Clight.Statement), (∀ x, (f x).declaredLabels = []) →
        ∀ l : List α, Clight.StatementList.declaredLabels (l.map f) = [] := by
    intro α f empty l
    induction l with
    | nil => rfl
    | cons x l ih =>
        simp only [List.map_cons, Clight.StatementList.declaredLabels, empty, ih,
          List.nil_append]
  have setterLabelsEmpty :
      Clight.StatementList.declaredLabels
          ((run.lowering.surfaceArguments.zipIdx.zip run.loweredArguments).map fun entry =>
            Clight.Statement.sequence (Clight.Statement.makeSeq (run.setupOf entry))
              (.call none
                (.variable header.setterIdentifier
                  (PartialApplicationHeaderClight.setterFunctionType LP64ClightContext.context))
                [.variable run.destination.generatedLocal.binding.identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
                  emittedNatLiteralClightExpr LP64ClightContext.context entry.1.2, entry.2])) =
        [] :=
    mapLabelsEmpty _ (fun entry => by
      change (Clight.Statement.makeSeq (run.setupOf entry)).declaredLabels ++ [] = []
      rw [run.setupLabels entry]
      rfl) _
  have prefixLabelsEmpty :
      Clight.StatementList.declaredLabels
          (papAllocationClightStatement header run.destination source info.signature.params.size
              arguments.size (LP64ClightContext.freshIdentifierSupply.certificate loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) ::
            (run.lowering.surfaceArguments.zipIdx.zip run.loweredArguments).map fun entry =>
              Clight.Statement.sequence (Clight.Statement.makeSeq (run.setupOf entry))
                (.call none
                  (.variable header.setterIdentifier
                    (PartialApplicationHeaderClight.setterFunctionType LP64ClightContext.context))
                  [.variable run.destination.generatedLocal.binding.identifier
                      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
                    emittedNatLiteralClightExpr LP64ClightContext.context entry.1.2, entry.2])) =
        [] := by
    simp only [Clight.StatementList.declaredLabels]
    rw [setterLabelsEmpty]
    simp [papAllocationClightStatement, Clight.Statement.declaredLabels]
  exact
    located.afterLetPrefix notTail run.lowering.prefixEmission run.prefixLowering
      prefixLabelsEmpty (located.entry.afterPapLet run valueShape)

end LocatedEntryRelation

/--
The run `run` of a partial-application let takes the source sequence of the lowered allocation
statement, setups and setter calls (`PapLetRun.prefixLowering`), followed by any statements `rest`,
to the source sequence of `rest`, with the temporaries `run.finalTemps` and the memory
`run.finalMemory` after the setters, under any continuation, at the function entry
`Clight1FunctionEntry program runtime`.
-/
theorem PapLetRun.targetSteps
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : CertiLean.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List CertiLean.Runtime.Value}
    (run :
      PapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (rest : List Clight.Statement) :
    ∃ traces,
      ClightSemantics.Steps (clightModel program runtime)
        (Laws.Clight1FunctionEntry program runtime)
        (.executing caller
          (Clight.Statement.sourceSeq
            ((papAllocationClightStatement header run.destination source
                info.signature.params.size arguments.size
                (LP64ClightContext.freshIdentifierSupply.certificate loweringState
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) ::
              (run.lowering.surfaceArguments.zipIdx.zip run.loweredArguments).map fun entry =>
                .sequence (Clight.Statement.makeSeq (run.setupOf entry))
                  (.call none
                    (.variable header.setterIdentifier
                      (PartialApplicationHeaderClight.setterFunctionType
                        LP64ClightContext.context))
                    [.variable run.destination.generatedLocal.binding.identifier
                        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
                      emittedNatLiteralClightExpr LP64ClightContext.context entry.1.2,
                      entry.2])) ++ rest))
          continuation targetLocals targetTemps targetMemory)
        traces
        (.executing caller (Clight.Statement.sourceSeq rest) continuation targetLocals
          run.finalTemps run.finalMemory) := by
  obtain ⟨traces, setters⟩ := run.setterRuns.steps_append rest caller continuation
  exact ⟨_, ClightSemantics.Steps.sourceSeq_head caller _ _ continuation targetLocals targetTemps
    targetMemory _ _ (by simp [papAllocationClightStatement])
    ((run.execution.steps _ (Laws.Clight1FunctionEntry program runtime) caller _).trans
      ((ClightSemantics.Steps.skip_afterSourceSeq caller _ continuation targetLocals _
        run.executionMemory).trans setters))⟩

/--
The recursive edge of the partial-application let `let x := pap f ys; next`, which is not a tail
call (`notTail`), through its run `run`: for a source step `valueStep` of the let to the
allocation of the closure of `f` over `values`, and a basic-block simulation `child` of `next`
with Clight tail `clightTail` from the lowering state after the setter statements, the temporaries
and the memory after the setters, at the function entry `Clight1FunctionEntry program runtime`,
for the source state after `x := pap f ys`, the let has the
resources of an ordinary-let edge (`Resources.ordinaryLet`) from the lowering state, locals,
temporaries and memory of the run, with the prefix of `PapLetRun.prefixLowering` and the steps of
`PapLetRun.targetSteps`.
-/
theorem PapLetRun.nonempty_resources
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {code : Name → Value} {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceState : CertiLean.Runtime.State}
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    {values : List CertiLean.Runtime.Value}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {next : Code .impure}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    (run :
      PapLetRun program runtime projectionIds header source code
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        declaration arguments values)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (valueStep :
      EvalLet (CertiLean.Runtime.model primitives) sourceState declaration.type
        declaration.value
        (sourceState.allocateClosure functionName info.signature.params.size values).1
        (sourceState.allocateClosure functionName info.signature.params.size values).2)
    (child :
      SemanticBridge.BasicBlockSimulation resultRelation directContext
        LP64ClightContext.context
        run.setterState (Laws.Clight1FunctionEntry program runtime) function continuation
        targetLocals run.finalTemps run.finalMemory sourceJoins
        ((sourceState.allocateClosure functionName info.signature.params.size values).1.write
          declaration.fvarId
          (sourceState.allocateClosure functionName info.signature.params.size values).2)
        next sourceResult clightTail) :
    Nonempty
      (RecursiveSimulation.BasicBlockSuccessor.Resources
        (initialLoweringState := loweringState) (initialLocals := targetLocals)
        (initialTemps := targetTemps) (initialMemory := targetMemory)
        (.ordinaryLet notTail) child (.letStep valueStep child.sourceExecution)) := by
  obtain ⟨_, steps⟩ :=
    run.targetSteps function continuation (child.clightStatements ++ clightTail)
  exact
    ⟨RecursiveSimulation.BasicBlockSuccessor.Resources.ordinaryLet notTail
      run.lowering.prefixEmission run.prefixLowering valueStep child
      (by simpa only [List.append_assoc] using steps)⟩

end CertiLean.CompCert.V318.Concrete.Runtime
