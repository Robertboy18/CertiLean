/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Ground
import CertiLean.EndToEnd.Closing.Module

/-!
# Modules whose bodies read statics and once cells

A module whose bodies read ground statics and closed terms through their once cells refines from
the caller worlds that satisfy a premise `warm` (the statics placed, the cells warm), and the
calls between its declarations refine from those worlds as well. This module states and proves
that, for every module and every premise that passes to later worlds:

* `WarmModuleCallee`: a declaration of the module compiled to a generated function whose body
  has a framed simulation at every root world that satisfies `warm`, under every call relation
  contained in the closed calls of the module whose typed calls refine from the caller worlds
  that satisfy `warm` (`CallsRefineWarm`);
* `bodiesRefineWarm_of_callees`: when every declaration is a `WarmModuleCallee`, the bodies of the
  module refine at the run predicate `ClightCallRunWarm warm` from all the arguments and from the
  arguments that the C functions take (`BothRun`, `BodiesRefineWith`);
* `WarmModuleCallee.ofReady`: the `WarmModuleCallee` of a generated callee whose body is
  certified at a table of statics and a table of once cells (`CalleeBodyReadyWith`), when `warm`
  places the statics (`StaticValues.PlacedAt`), warms the cells (`OnceStatics.Warm`), passes to
  later worlds and larger sets of reserved blocks, and every closed call of a name of a table
  returns its value; `warmTables` gives the last two premises for the premise that is exactly the
  placement and the warm cells; `WarmModuleCallee.ofReadyCold` is its instance at no tables and
  the trivial premise; `WarmModuleCallee.ofTables` is it over the primitives that answer the
  stored names by the warm read, whose closed calls of a name of a table are that read
  (`closedCall_read`);
* `lower_refines_warm`: the typed closed calls of the module refine from the caller worlds that
  satisfy `warm` in both forms (by the call knot `callsRefineWith_closeCalls` at the run predicate
  `BothRun (ClightCallRunWarm warm)`), and so do its bodies;
* `CallsRefineWith.withWarmCells`: the typed calls of primitives that answer the names with a
  stored value by the warm read refine at every run predicate when those of the primitives do and
  no stored name is mapped;
* `Closing.WarmModuleCallRefinesAt` and `Closing.warmModuleCallRefines_linked_at`: the members of
  a module linked with header-table functions, each a `WarmModuleCallee` over the primitives that
  return the stored values, refine their bodies under the closed calls of the module from the
  caller worlds that satisfy `warm` (compiler IR → C refinement under the premise `warm`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
A declaration `declaration` of the module `P`, compiled to a generated function of `functions`,
whose body runs from the caller worlds that satisfy `warm`: its `GeneratedCallee` `callee`, whose
declaration is `declaration` and whose lowered function is the one `functions` maps
`declaration.name` to, and the framed located recursive simulation of its body called with `stop`
(`FramedLocatedRecursive`) at the declaration's result type for every terminating source run, at
every root world and root memory that satisfy `warm` at reserved blocks valid in the root memory,
over the primitives whose calls are any relation `R` contained in the closed calls of `P` whose
typed calls refine from the caller worlds that satisfy `warm` (`CallsRefineWarm warm P functions
R`), also from the arguments that the C functions take (`EntriesRun`).
-/
structure WarmModuleCallee (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (declaration : Decl .impure) : Type where
  /-- The generated callee of `declaration`. -/
  callee : GeneratedCallee program runtime
  /-- The callee is the one of `declaration`. -/
  declaration_eq : callee.declaration = declaration
  /-- `functions` maps the name of `declaration` to the lowered function of the callee. -/
  functionLookup : functions declaration.name = some callee.lowered.function
  /-- The framed simulation of the body at every root that satisfies `warm`. -/
  recursive :
    ∀ R : Source.CallRel (Runtime.model primitives),
      (∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result) →
      CallsRefineWarm warm program runtime projectionIds P functions R →
      CallsRefineWith
        (fun name => EntriesRun (ClightCallRunWarm warm program runtime projectionIds) P name) P
        functions R →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        (result : Runtime.Value) (bodyState : Runtime.State),
        warm reserved rootAllocation rootMemory →
        (∀ block, reserved block → rootMemory.validBlock block) →
        FramedLocatedRecursive program runtime { primitives with call := R } projectionIds
          callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
          rootMemory declaration.type JoinEnv.empty (.returned result bodyState) callee.code

/--
**The module theorem from warm caller worlds.** If every declaration of the module `P` is a
`WarmModuleCallee` of `functions` at a premise `warm` that passes to later worlds
(`WarmTransport`), the bodies of `P` refine at the run predicate `ClightCallRunWarm warm` in both
forms (`BothRun`, `BodiesRefineWith`): every terminating run of a body under a call relation `R`
contained in the closed calls of `P` whose typed calls refine from the caller worlds that satisfy
`warm` in both forms, entered with arguments of the parameter types, is a `ClightCallRunWarm warm`
of the declaration's lowered function whose result has the declaration's result type, from the
arguments that the function takes (`nonvoidEntries`) and so from all the arguments. The body
simulation is taken at the caller's world, where `warm` holds after the callee's entry allocation
(`transport`), through `GeneratedCallee.callRun_at`.
-/
theorem bodiesRefineWarm_of_callees
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (transport : WarmTransport warm)
    (callees :
      ∀ d ∈ P, WarmModuleCallee warm program runtime projectionIds P primitives functions d) :
    BodiesRefineWith (BothRun (ClightCallRunWarm warm program runtime projectionIds) P) P
      primitives functions := by
  intro R closed refined d member body value function mapped arguments state entryState result
    bodyState typed bound execution
  obtain ⟨callee, rfl, functionLookup, recursive⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  have ran :
      ClightCallRunWarm warm program runtime projectionIds callee.lowered.function
        (GeneratedValueType · callee.declaration.type)
        (nonvoidEntries callee.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result :=
    fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
        temporary relation holds reservedValid related casted =>
      callee.callRun_at (invariant := fun _ => True) caller callerLocals callerTemps
        continuation temporary
        (fun entryLocals _ rootAllocation extension =>
          (recursive R closed (refined.imp fun _ _ _ _ _ _ _ ran => ran.1)
            (refined.imp fun _ _ _ _ _ _ _ ran => ran.2) entryLocals rootAllocation reserved
            memory result bodyState
            (transport _ _ _ _ _ holds extension (Memory.State.PreservesReservedBlocks.refl _ _))
            reservedValid).on _)
        ((Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans bound)
        (SourceStateTyped.of_bindParams callee.parameterTypes typed
          (SourceStateTyped.enter callee.directContext state) bound)
        trivial execution relation reservedValid related casted
  exact ⟨fun reserved allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary relation holds reservedValid related casted =>
    ran reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds reservedValid
      (related.nonvoid (bindParams_length_eq_of_some bound) callee.parameters_length casted)
      casted, .inl ⟨_, member, rfl, ran⟩⟩

/--
**A warm module callee from a body certified at a table of statics and a table of once cells.**

The generated callee `callee` of a declaration of the module `P`, in the checked program
`program` assembled from `certified` (`checkedProgramInput`) and emitted in the context of the
function section `resolved` (`baseContext_eq`), whose Clight function `functions` maps its name to
(`functionLookup`), is a `WarmModuleCallee` at the premise `warm` when its body is certified at
the statics `pointers` and the once cells `cells` (`CalleeBodyReadyWith … false pointers cells
false`) and, for source values `value` whose value at the name of each entry of `cells` has the
IR type of the entry (`valueTyped`):

* every caller world that satisfies `warm` places the statics with the values `value` at the
  signatures of the context of `callee` (`placed`, `StaticValues.PlacedAt`) and warms the cells
  (`cellsWarm`, `OnceStatics.Warm`);
* `warm` passes to later worlds (`transport`) and to larger sets of reserved blocks (`mono`);
* every closed call of `P` of the name of an entry of `pointers` (`reads`) or of `cells`
  (`onceReads`) leaves the state unchanged and returns the value of the name, as under
  `Primitives.withWarmCells` at a name that no declaration of `P` has.

The simulation is `CalleeBodyReadyWith.framedLocatedRecursive` at the root, where every cell is
filled (`RootFrame.OnceFilled.of_warm`), at the declaration's result type, whose representation
every return of the body has (`JoinedCallee.returnTypesReady`).
-/
def WarmModuleCallee.ofReady
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (functionLookup : functions callee.declaration.name = some callee.lowered.function)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        false pointers cells false false callee.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (placed :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
          allocation memory)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1) :
    WarmModuleCallee warm program runtime projectionIds P primitives functions
      callee.declaration where
  callee := callee
  declaration_eq := rfl
  functionLookup := functionLookup
  recursive _ closed refined entries _ _ _ _ _ _ holds reservedValid :=
    CalleeBodyReadyWith.framedLocatedRecursive checkedProgramInput baseContext_eq closed refined
      (fun _ _ => entries) ready callee.returnTypesReady (staticValue := value) (placed holds)
      (fun entry member => fun call => reads entry member (closed _ _ _ _ _ call))
      (value := value) valueTyped
      (fun member => fun initSymbol =>
        RootFrame.OnceFilled.of_warm (cellsWarm holds)
          (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member) reservedValid
          initSymbol)
      (fun entry member => fun call => onceReads entry member (closed _ _ _ _ _ call))
      (fun allowed => nomatch allowed) ⟨transport, mono, holds⟩

/-- `WarmModuleCallee.ofReady` at no statics and no once cells: a body certified without tables
(`CalleeBodyReadyWith … false [] [] false`) is a `WarmModuleCallee` at the trivial premise, for
every choice `value` of stored values (no name reads one). -/
def WarmModuleCallee.ofReadyCold
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (functionLookup : functions callee.declaration.name = some callee.lowered.function)
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        false [] [] false false callee.code)
    (value : Name → SourceValue) :
    WarmModuleCallee (fun _ _ _ => True) program runtime projectionIds P primitives functions
      callee.declaration :=
  WarmModuleCallee.ofReady callee checkedProgramInput baseContext_eq functionLookup ready value
    (fun _ member => by cases member)
    (fun _ _ _ _ => StaticValues.placed_nil _ _ _ _ _)
    (fun _ _ _ _ => OnceStatics.warm_nil _ _ _ _ _)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ member => by cases member) (fun _ member => by cases member)

/-- A closed call of the module `P` of a name that no declaration of `P` has is a primitive call:
when every primitive call of the name leaves the state unchanged and returns `value` (`reads`), so
does every closed call of it. -/
theorem closedCall_read {P : List (Decl .impure)} {primitives : Runtime.Primitives} {name : Name}
    {value : Runtime.Value}
    (reads :
      ∀ {arguments state finalState result},
        primitives.call name arguments state finalState result →
          finalState = state ∧ result = value)
    (undeclared : ∀ d ∈ P, d.name ≠ name)
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result) :
    finalState = state ∧ result = value := by
  rcases Source.closedCall_cases call with primitive | ⟨d, member, named, -⟩
  · exact reads primitive
  · exact absurd named (undeclared d member)

/--
**A warm module callee over the primitives that answer the stored names by the warm read.**

`WarmModuleCallee.ofReady` over `primitives.withWarmCells stored`, for a body certified over
`primitives` (`ready`) at the statics `pointers` and the once cells `cells`, when the context of
the callee calls no stored name as a standard extern (`externs`) and `functions` maps no stored
name (`unmapped`), both through `CalleeBodyReadyWith.withWarmCells`, `stored` holds the value `value` of the name of every entry
of both tables (`storedPointers`, `storedCells`) and no declaration of the module `P` has the name
of an entry (`undeclared`): every closed call of such a name is then the warm read of its value
(`closedCall_read`, `Primitives.withWarmCells_call_eq`). The premises `placed`, `cellsWarm`,
`transport` and `mono` are those of `WarmModuleCallee.ofReady`.
-/
def WarmModuleCallee.ofTables
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (functionLookup : functions callee.declaration.name = some callee.lowered.function)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {stored : Name → Option Runtime.Value}
    (externs :
      ∀ name info cName, (stored name).isSome = true →
        Direct.requireFunction callee.directContext name = .ok info →
          info.callMode ≠ .standardExtern cName)
    (unmapped : ∀ name, (stored name).isSome = true → functions name = none)
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        false pointers cells false false callee.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (storedPointers : ∀ entry ∈ pointers, stored entry.1 = some (value entry.1))
    (storedCells : ∀ entry ∈ cells, stored entry.1 = some (value entry.1))
    (undeclared :
      ∀ d ∈ P, (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    (placed :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
          allocation memory)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (transport : WarmTransport warm) (mono : WarmMono warm) :
    WarmModuleCallee warm program runtime projectionIds P (primitives.withWarmCells stored)
      functions callee.declaration :=
  WarmModuleCallee.ofReady callee checkedProgramInput baseContext_eq functionLookup
    (CalleeBodyReadyWith.withWarmCells externs unmapped ready) value valueTyped placed cellsWarm
    transport mono
    (fun entry member =>
      closedCall_read
        (fun call =>
          CertiLean.Runtime.Primitives.withWarmCells_call_eq (storedPointers entry member) call)
        fun d declared => (undeclared d declared).1 entry member)
    (fun entry member =>
      closedCall_read
        (fun call =>
          CertiLean.Runtime.Primitives.withWarmCells_call_eq (storedCells entry member) call)
        fun d declared => (undeclared d declared).2 entry member)

/-- The premise that a table of statics is placed at the signatures of a direct context and a
table of once cells is warm passes to later worlds and to larger sets of reserved blocks: the
premises `transport` and `mono` of `WarmModuleCallee.ofReady` at it, whose `placed` and
`cellsWarm` are its two halves. -/
theorem warmTables (context : EmitC.Direct.Context) (input : Clight.ProgramInput)
    (statics : StaticValues) (cells : OnceStatics) :
    WarmTransport (fun reserved allocation memory =>
        statics.PlacedAt context input reserved allocation memory ∧
          cells.Warm input reserved allocation memory) ∧
      WarmMono (fun reserved allocation memory =>
        statics.PlacedAt context input reserved allocation memory ∧
          cells.Warm input reserved allocation memory) :=
  ⟨(StaticValues.PlacedAt.warmTransport context input statics).and
      (OnceStatics.Warm.warmTransport input cells),
    (StaticValues.PlacedAt.warmMono context input statics).and
      (OnceStatics.Warm.warmMono input cells)⟩

/-- `ClightCallRunWarm` holds at every weaker result predicate. -/
theorem ClightCallRunWarm.mono {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped weaker : Runtime.Value → Prop} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    (ran :
      ClightCallRunWarm warm program runtime projectionIds function resultTyped arguments state
        finalState result)
    (weaken : resultTyped result → weaker result) :
    ClightCallRunWarm warm program runtime projectionIds function weaker arguments state
      finalState result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds reservedValid related casted =>
    let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        valueRelated, typed⟩ :=
      ran reserved allocation memory argumentValues caller callerLocals callerTemps continuation
        temporary relation holds reservedValid related casted
    ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      valueRelated, weaken typed⟩

/--
**The lowering of a module whose bodies read statics and once cells refines from warm caller
worlds (compiler IR → C refinement under the premise `warm`).**

Let every declaration of the module `P` be a `WarmModuleCallee` of `functions` at the premise
`warm` over the primitives `primitives` with the partial applications at the arities of `P` (for
instance `WarmModuleCallee.ofReady`), let `warm` pass to later worlds (`transport`), and let the
typed primitive calls of `primitives` refine over `functions` from the caller worlds that satisfy
`warm`, from all the arguments and from the arguments that the C functions take (`primitiveRuns`,
`BothRun`; `CallsRefineWith.both` of `CallsRefine.warm` of plain refining calls of names that `P`
does not declare). Then the typed calls of the closed calls of `P` refine from those worlds in
both forms: each keeps the caller's local reads and is a `ClightCallRunWarm warm` of the lowered
function of the called declaration whose result has the declaration's result type; and the bodies
of `P` refine at `BothRun (ClightCallRunWarm warm)` (`BodiesRefineWith`,
`bodiesRefineWarm_of_callees`), which at the closed calls of `P` gives the `ClightCallRunWarm warm`
of every terminating run of a body.
-/
theorem lower_refines_warm
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (transport : WarmTransport warm)
    (callees :
      ∀ d ∈ P,
        WarmModuleCallee warm program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d)
    (primitiveRuns :
      CallsRefineWith (BothRun (ClightCallRunWarm warm program runtime projectionIds) P) P
        functions primitives.call) :
    CallsRefineWith (BothRun (ClightCallRunWarm warm program runtime projectionIds) P) P functions
        (primitives.closeCalls P).call ∧
      BodiesRefineWith (BothRun (ClightCallRunWarm warm program runtime projectionIds) P) P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions :=
  have bodies := bodiesRefineWarm_of_callees transport callees
  ⟨callsRefineWith_closeCalls
    (run := BothRun (ClightCallRunWarm warm program runtime projectionIds) P)
    (fun _ _ _ _ _ _ _ _ weaken ran =>
      ⟨ran.1.mono weaken, ran.2.imp fun _ entry => entry.mono weaken⟩)
    primitiveRuns bodies, bodies⟩

/-- The typed calls of the primitives `primitives` with the names that have a stored value in
`stored` answered by the warm read (`Primitives.withWarmCells`) refine over `functions` at every run
predicate `run` when the typed calls of `primitives` do and `functions` maps no name with a stored
value (`unmapped`): the call of a stored name imposes nothing, every other call is a call of
`primitives` (`Primitives.withWarmCells_call_other`). At `ClightCallRun` it is the statement for
`CallsRefine`, at the counted runs the one for `CountedCallsRefine`. -/
theorem CallsRefineWith.withWarmCells
    {run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {primitives : Runtime.Primitives} {stored : Name → Option Runtime.Value}
    (refines : CallsRefineWith run P functions primitives.call)
    (unmapped : ∀ name value, stored name = some value → functions name = none) :
    CallsRefineWith run P functions (primitives.withWarmCells stored).call := by
  intro name arguments state finalState result call function mapped
  cases found : stored name with
  | some value =>
      rw [unmapped name value found] at mapped
      cases mapped
  | none =>
      have primitive := call.2
      rw [CertiLean.Runtime.Primitives.withWarmCells_call_other found] at primitive
      exact refines name arguments state finalState result ⟨call.1, primitive⟩ function mapped

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body
`code` of the declaration `declaration` under the closed calls of the module `P` over the stored
values `stored`, from the caller worlds that satisfy `warm`, in the runtime interface `runtime` at
the projection identifiers `projectionIds`: in the model of the top-half primitives whose calls of
the names with a stored value return it (`Primitives.withWarmCells stored`) and whose calls of the
declarations of `P` run their bodies (`Primitives.closeCalls P`), every terminating run of `code`
entered with arguments of the parameter types of `declaration`, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState` is a `ClightCallRunWarm warm` of `function`
from `state` to `Source.Model.leave state bodyState` with `result`, which has the generated type
of the result type of `declaration`. At `warm := fun _ _ _ => True` and no stored value it states
the runs of `ModuleCallRefinesAt` from every caller world satisfying the trivial premise.
-/
def WarmModuleCallRefinesAt (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (stored : Name → Option SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model ((Source.Model.prims.withWarmCells stored).closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model ((Source.Model.prims.withWarmCells stored).closeCalls P))
        .empty entryState code (.returned result bodyState) →
    ClightCallRunWarm warm program runtime projectionIds function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/--
**The members of a module that read statics and once cells, linked with header-table functions,
refine under its closed calls from warm caller worlds, in every runtime interface (compiler IR → C refinement
under the premise `warm`).**

Let `members` be inputs of C definitions whose programs and program certificates are those of
`input`, `links` a list of extern names with Clight functions, each a `Header.ExternLink`,
`runtime` a runtime interface and `projectionIds` projection identifiers, `warm` a premise of the
caller world that passes to later worlds (`transport`), and `stored` the stored values of the
names the bodies read. When every member's declaration is a `WarmModuleCallee` at `warm` of the
module `members.map Input.declaration` at the function map `moduleLinkedFunctions members links`
over the top-half primitives that return the stored values (`Primitives.withWarmCells stored`)
with the partial applications at the arities of the module (`callees`, for instance
`WarmModuleCallee.ofReady`), no member is named by a modeled extern (`notExtern`) and the function
map maps no name with a stored value (`unmapped`), then for every member `member` whose
declaration has the body `member.code` (`value`) and whose name the map takes to its Clight
function (`lookup`), that function refines the body under the closed calls of the module over
`stored` from the caller worlds that satisfy `warm` (`WarmModuleCallRefinesAt`). The primitive
calls refine as in `moduleCallRefines_linked_at` (`CallsRefine.or`,
`Header.callsRefine_externLinks`), from every caller world (`CallsRefine.warm`), in both forms at
names that no member has (`CallsRefineWith.both`), then under the warm reads
(`CallsRefineWith.withWarmCells`); the knot is `lower_refines_warm`.
-/
theorem warmModuleCallRefines_linked_at {input : Input} {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport warm) {stored : Name → Option SourceValue}
    (callees :
      ∀ member ∈ members,
        Nonempty
          (WarmModuleCallee warm input.program runtime projectionIds (members.map Input.declaration)
            ((Source.Model.prims.withWarmCells stored).withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleLinkedFunctions members links) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (unmapped :
      ∀ name value, stored name = some value → moduleLinkedFunctions members links name = none)
    {member : Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    WarmModuleCallRefinesAt warm input.program runtime projectionIds stored
      (members.map Input.declaration) member.function member.declaration member.code := by
  have undeclared : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := by
    intro d declarationMem
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    exact notExtern other otherMem
  obtain ⟨header⟩ := input.headerCertificates.2
  have primitiveRuns :
      CallsRefine input.program runtime projectionIds (members.map Input.declaration)
        (moduleLinkedFunctions members links) Source.Model.prims.call := by
    rw [moduleLinkedFunctions_eq_or]
    exact CallsRefine.or
      (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
        moduleFunctions_eq_none_of_mem_primNames notExtern
          (Source.Model.Prim.mem_primNames primitive))
      ((Header.callsRefine_externLinks input.programCertificate input.program rfl header runtime
        projectionIds linked undeclared).mono fun _ _ _ _ _ call => call)
  have refined := lower_refines_warm transport
    (fun declaration declarationMem => Classical.choice (by
      obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
      exact callees other otherMem))
    (CallsRefineWith.withWarmCells
      (CallsRefineWith.both (primsCall_outside undeclared) (CallsRefine.warm warm primitiveRuns))
      unmapped)
  intro arguments state entryState result bodyState typed bound execution
  exact (refined.2
    ((Source.Model.prims.withWarmCells stored).closeCalls (members.map Input.declaration)).call
    (fun _ _ _ _ _ call => call) refined.1 member.declaration (List.mem_map_of_mem mem)
    member.code value member.function lookup arguments state entryState result bodyState typed
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model ((Source.Model.prims.withWarmCells stored).withPartialApply
        (GlobalInfo.ofDecls (members.map Input.declaration))))
      ((Source.Model.prims.withWarmCells stored).closeCalls (members.map Input.declaration)).call
      _ _ _).symm.trans bound)
    execution).1

end CertiLean.EndToEnd.Closing
