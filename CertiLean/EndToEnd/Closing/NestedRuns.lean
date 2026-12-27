/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.CodePointers
public import CertiLean.Contract.Counted.Run
public import CertiLean.EndToEnd.Closing.Closure.ModuleAt
public import CertiLean.Simulation.Concrete.Body.Validate
public import CertiLean.Simulation.Concrete.Closure.CalleeRuns
public import CertiLean.Simulation.Concrete.Closure.NestedCalls
public import CertiLean.Simulation.Header.Inline.CallSiteSteps

/-!
# The runs of the closures that a module builds, at every nesting depth

The claim of a body that applies closures has a premise on the runs of the called functions. For a
function that the module partially applies itself, its own body is certified in the same module, so
its runs follow from the claims of the members. The derivation is by induction on the nesting depth
of the applications (`gradedCalls`): the bodies called at depth `depth + 1` apply closures whose
calls are at `depth`.

* `CalleeRunWithin`, `CalleesRunWithin`: a call, and all calls of a relation, are runs of the
  functions that the code map points to, at a premise on the world, the source state and the memory
  and inside every root frame;
* `ArgumentClosuresRun` (`ClosureModuleAt.lean`): the premise that stays, on the functions that the
  module does not partially apply itself;
* `ClosureCode`: the C function that `lean_apply_n` calls for a closure of a declaration;
  `ClosureCode.of_check` gives it from one Boolean check (`builtCheck`) and one equation of C types,
  and `ClosureCode.stoppedRun` and `ClosureCode.calleeRun` turn a claim about this C function into
  the run of a callee, the latter inside every root frame;
* `BuiltCode`, `BuiltCode.of_checks`: the same for all functions that the module partially applies;
* `calleesRun_gradedCalls`: the calls at a depth are runs of the functions that the code map points
  to, inside every root frame, at each premise of a family on the world, the source state and the
  memory and a premise `warm` on the callers, when the calls of the other functions are at the
  depths up to this one. `calleesRun_nestedCalls` is the instance at one relation for all depths.

The results hold for every program, module, family of runtimes with one trace and depth. Claim
compiler IR → C refinement.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- A call is a run of the function that `code` points to, at the premise `good` and inside every
root frame where `warm` holds at the root: what `CalleesRunWith` asks of a call at `good` and the
caller worlds of the frame (`RootFrame.WarmWithin`), for all locals of the frame in every
runtime. -/
def CalleeRunWithin (program : CheckedProgram) (base : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) : SourceCalls :=
  fun name arguments state finalState result =>
    ∀ (runtime : Concrete.Runtime.Interface) (reserved : Block → Prop) (rootMemory : Memory.State)
      (returnType : Expr)
      (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (rootAllocation : BlockAllocation),
      ∃ function,
        (clightModel program base).findFunction (code name) = some (.internal function) ∧
          ClightSemantics.functionType function =
            ClosureApplicationRuntimeLayer.calleeFunctionType arguments.length ∧
          CountedStoppedCallRunWith program base projectionIds code function 0
            [good,
              RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation]
            arguments state finalState result

/-- Every call of `call` is a run of the function that `code` points to, at the premise `good` and
inside every root frame where `warm` holds at the root (`CalleeRunWithin`). -/
def CalleesRunWithin (program : CheckedProgram) (base : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value) (call : SourceCalls)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) : Prop :=
  ∀ ⦃name arguments state finalState result⦄, call name arguments state finalState result →
    CalleeRunWithin program base projectionIds code good warm name arguments state finalState result

/-- **`lean_apply_n` may call `function` for a closure of the function of `declaration`**: `code`
points to it in `program`, it has the type through which `lean_apply_n` calls it, and the parameters
of `declaration` have object types, none of them void. The lookup of a function does not depend on
the runtime `base`. -/
structure ClosureCode (program : CheckedProgram) (base : Concrete.Runtime.Interface)
    (code : Name → Value) (declaration : Decl .impure) (function : Clight.Function) : Prop where
  objects :
    ∀ parameter ∈ declaration.params.toList,
      Direct.isObjectType parameter.type = true ∧ parameter.type.isVoid = false
  found :
    (clightModel program base).findFunction (code declaration.name) = some (.internal function)
  type :
    ClightSemantics.functionType function =
      ClosureApplicationRuntimeLayer.calleeFunctionType declaration.params.toList.length

/-- The code of a function that `lean_apply_n` may call is a pointer, as the block of a closure of
this function asks. -/
theorem ClosureCode.pointer {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {code : Name → Value} {declaration : Decl .impure} {function : Clight.Function}
    (here : ClosureCode program base code declaration function) :
    ∃ block offset, code declaration.name = .pointer block offset := by
  have found := here.found
  cases value : code declaration.name with
  | pointer block offset => exact ⟨block, offset, rfl⟩
  | _ => rw [value] at found; cases found

/-- The C side of the functions `built` that the module `P` partially applies: the function map
gives each a C function that `lean_apply_n` may call for its closures (`ClosureCode`). -/
def BuiltCode (program : CheckedProgram) (base : Concrete.Runtime.Interface)
    (functions : Name → Option Clight.Function) (P : List (Decl .impure)) (code : Name → Value)
    (built : List Name) : Prop :=
  ∀ declaration ∈ P, declaration.name ∈ built →
    ∃ function, functions declaration.name = some function ∧
      ClosureCode program base code declaration function

/-- `builtCheck context declaration identifier`: every parameter of `declaration` has an object type
and none is void, and the emitter's function table of `context` has its name, with a C function
whose C types translate (`papSourceCheck`) and whose C name has the LP64 identifier `identifier`. -/
def builtCheck (context : Direct.Context) (declaration : Decl .impure)
    (identifier : Clight.Ident) : Bool :=
  (declaration.params.toList.all fun parameter =>
      Direct.isObjectType parameter.type && !parameter.type.isVoid) &&
    match Direct.requireFunction context declaration.name with
    | .ok info =>
        papSourceCheck info &&
          decide (LP64ClightContext.context.identifier info.cName = some identifier)
    | .error _ => false

/-- `ClosureCode` from a check. When `code` gives every function that the emitter's table of
`context` can partially apply the pointer to its block (`pointers`), and `target` is a call target
of the program whose identifier the emitter's table has for `declaration` (`checked`) and whose C
function has the type through which `lean_apply_n` calls it (`type`), then `lean_apply_n` may call
this C function for the closures of `declaration`. -/
theorem ClosureCode.of_check {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {functions : Name → Option Clight.Function} {code : Name → Value} {context : Direct.Context}
    {declaration : Decl .impure} (pointers : CodePointers program context code)
    (target : CallTarget program functions)
    (checked : builtCheck context declaration target.identifier = true)
    (type :
      ClightSemantics.functionType target.function =
        ClosureApplicationRuntimeLayer.calleeFunctionType declaration.params.toList.length) :
    ClosureCode program base code declaration target.function := by
  rw [builtCheck, Bool.and_eq_true] at checked
  obtain ⟨objects, table⟩ := checked
  refine ⟨fun parameter parameterMem => ?_, ?_, type⟩
  · simpa using List.all_eq_true.mp objects parameter parameterMem
  · split at table
    · rename_i info require
      rw [Bool.and_eq_true] at table
      obtain ⟨checked, identified⟩ := table
      have identifierResolution := of_decide_eq_true identified
      unfold papSourceCheck at checked
      split at checked
      · rename_i resultType argumentTypes resultEmission argumentEmission
        obtain ⟨-, translated⟩ := Bool.and_eq_true _ _ ▸ checked
        split at translated
        · rename_i functionType translation
          obtain ⟨block, symbol, found⟩ :=
            CertiLean.Runtime.Header.Inline.exists_codeBlock_of_member target.definitionNamesNodup
              target.member base
          rw [pointers
            { requireFunctionEmission := require
              surfaceResultType := resultType
              surfaceArgumentTypes := argumentTypes
              resultTypeEmission := resultEmission
              argumentTypesEmission := argumentEmission
              identifier := target.identifier
              clightFunctionType := functionType
              identifierResolution
              functionTypeTranslation := translation } block symbol]
          exact found base
        · cases translated
      · cases checked
    · cases table

/-- `BuiltCode` from checks: `ClosureCode.of_check` for each member of `members` with a name in
`built`. -/
theorem BuiltCode.of_checks {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {functions : Name → Option Clight.Function} {members : List Input} {code : Name → Value}
    {built : List Name} {context : Direct.Context}
    (pointers : CodePointers program context code)
    (checks :
      ∀ member ∈ members, member.declaration.name ∈ built →
        ∃ target : CallTarget program functions,
          target.name = member.declaration.name ∧
            builtCheck context member.declaration target.identifier = true ∧
            ClightSemantics.functionType target.function =
              ClosureApplicationRuntimeLayer.calleeFunctionType
                member.declaration.params.toList.length) :
    BuiltCode program base functions (members.map Input.declaration) code built := by
  intro declaration declared mem
  obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp declared
  obtain ⟨target, named, checked, type⟩ := checks member memberMem mem
  exact ⟨target.function, named ▸ target.functionLookup, .of_check pointers target checked type⟩

section Runs

variable {program : CheckedProgram} {base : Concrete.Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {code : Name → Value}
  {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}

/-- **A claim about the C function of a closure is the run of a callee.** Let `lean_apply_n` call
`function` for the closures of `declaration` (`target`). In a runtime with one trace (`silent`), a
run of `function` at arguments of the parameter types (`typed`), at a premise `good` that is the
counts, the closure blocks at `code` and every member of `extra` (`holds`), is the run that
`lean_apply_n` makes, at the premises `extra`. -/
theorem ClosureCode.stoppedRun {runtime : Concrete.Runtime.Interface} {declaration : Decl .impure}
    {function : Clight.Function} (target : ClosureCode program base code declaration function)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped declaration.params.toList arguments)
    (run :
      ClightCallRunAt good program runtime projectionIds function resultTyped
        (nonvoidEntries declaration.params.toList arguments) state finalState result)
    (silent : ∀ trace : runtime.Trace, trace = runtime.emptyTrace)
    (holds :
      ∀ (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State),
        good allocation state memory ↔
          CountsReady 0 allocation state memory ∧
            EmbeddedClosureHeapRelation allocation.embedding code state.heap memory ∧
              ∀ premise ∈ extra, premise allocation state memory) :
    ∃ function,
      (clightModel program runtime).findFunction (code declaration.name) =
          some (.internal function) ∧
        ClightSemantics.functionType function =
          ClosureApplicationRuntimeLayer.calleeFunctionType arguments.length ∧
        CountedStoppedCallRunWith program runtime projectionIds code function 0 extra arguments
          state finalState result := by
  have objects := target.objects
  have type := target.type
  rw [nonvoidEntries_of_nonvoid fun parameter member => (objects parameter member).2] at run
  have types :
      function.parameters.map Prod.snd =
        List.replicate declaration.params.toList.length
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) := by
    simp only [ClightSemantics.functionType,
      ClosureApplicationRuntimeLayer.calleeFunctionType, Clight.CType.function.injEq] at type
    exact type.1
  refine ⟨function, target.found, by rw [type, typed.length_eq],
    run.stoppedWith silent ?_ holds⟩
  intro allocation memory targets related
  rw [types]
  exact argumentsCasted_of_objects (fun parameter member => (objects parameter member).1) typed
    related

/-- **A claim about the C function of a closure is the run of a callee, inside every root frame.**
Let `lean_apply_n` call `function` for the closures of `declaration` (`target`). A run of `function`
at arguments of the parameter types (`typed`) from the callers where `warm` holds (`run`), at a
premise `good` that gives the closure blocks at `code` (`closureHeap`) and in a runtime with one
trace (`silent`), is the run that `lean_apply_n` makes, at `good` and the caller worlds of every
root frame. -/
theorem ClosureCode.calleeRun {runtime : Concrete.Runtime.Interface} {declaration : Decl .impure}
    {function : Clight.Function} (target : ClosureCode program base code declaration function)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped declaration.params.toList arguments)
    (run :
      ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds function
        resultTyped (nonvoidEntries declaration.params.toList arguments) state finalState result)
    (closureHeap :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄,
        good allocation state memory →
          EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (silent : ∀ trace : runtime.Trace, trace = runtime.emptyTrace) :
    CalleeRunWithin program runtime projectionIds code good warm declaration.name arguments state
      finalState result := by
  intro _ reserved rootMemory returnType targetLocals rootAllocation
  refine target.stoppedRun typed
    (run.within transport mono (reserved := reserved) (rootMemory := rootMemory)
      (returnType := returnType) (targetLocals := targetLocals) (rootAllocation := rootAllocation))
    silent fun _ _ _ => ⟨?_, ?_⟩
  · rintro ⟨⟨counts, holds⟩, within⟩
    refine ⟨counts, closureHeap holds, fun premise member => ?_⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact holds
    · obtain rfl := List.mem_singleton.mp member
      exact within
  · rintro ⟨counts, -, held⟩
    exact ⟨⟨counts, held _ (List.mem_cons_self ..)⟩,
      held _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩

variable {primitives : CertiLean.Runtime.Primitives} {globals : GlobalInfo}
  {P : List (Decl .impure)} {functions : Name → Option Clight.Function} {built : List Name}

/-- **The calls of closures at a depth are runs, inside every root frame.** Let `good i` be a family
of premises, each of which gives the closure blocks at `code` (`closureHeap`), and `runtimes i` a
family of runtimes with one trace for each (`silent`); in a claim, `i` is the world and the heap at
the entry of a body. Let `warm` be a premise on the callers that passes to later worlds and to more
reserved blocks (`transport`, `mono`). At each depth up to `depth` let the calls of `calls` at that
depth outside `built` be runs in the runtime of that depth (`arguments`), and let the functions of
`built` have their C functions at `code` (`builtCode`). If at each smaller depth whose calls are
runs the claim holds, in the next runtime, for the bodies of `built` over the applications of these
calls (`refines`), then the calls of `gradedCalls` at `depth` are runs in the runtime of `depth`. -/
theorem calleesRun_gradedCalls {ι : Sort _} {calls : Nat → SourceCalls}
    {good : ι → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (closureHeap :
      ∀ i ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄, good i allocation state memory →
          EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    {runtimes : ι → Nat → Concrete.Runtime.Interface}
    (silent :
      ∀ i depth, ∀ trace : (runtimes i depth).Trace, trace = (runtimes i depth).emptyTrace)
    (builtCode : BuiltCode program base functions P code built) {depth : Nat}
    (arguments :
      ∀ below ≤ depth, ∀ i,
        CalleesRunWithin program (runtimes i below) projectionIds code
          (fun name arguments state finalState result =>
            name ∉ built ∧ calls below name arguments state finalState result)
          (good i) warm)
    (refines :
      ∀ below < depth,
        (∀ i,
          CalleesRunWithin program (runtimes i below) projectionIds code
            (gradedCalls primitives globals P built calls below) (good i) warm) →
          ∀ i, ∀ declaration ∈ P, declaration.name ∈ built →
            ∀ {body : Code .impure}, declaration.value = .code body →
              ∀ {function : Clight.Function}, functions declaration.name = some function →
                ∀ arguments state finalState result,
                  BodyCall primitives globals P declaration body
                      (gradedCalls primitives globals P built calls below) arguments state
                      finalState result →
                    ClightCallRunAtWarm (WithCounts 0 (good i)) warm program
                      (runtimes i (below + 1)) projectionIds function
                      (GeneratedValueType · declaration.type)
                      (nonvoidEntries declaration.params.toList arguments) state finalState
                      result) :
    ∀ i,
      CalleesRunWithin program (runtimes i depth) projectionIds code
        (gradedCalls primitives globals P built calls depth) (good i) warm := by
  intro i _ _ _ _ _ called
  refine gradedCalls_induction
    (holds := fun depth name arguments state finalState result =>
      ∀ i, CalleeRunWithin program (runtimes i depth) projectionIds code (good i) warm name arguments
        state finalState result)
    (fun below le _ _ _ _ _ other called i => arguments below le i ⟨other, called⟩)
    (fun below lt runs declaration declared member _ value _ _ _ _ _ run i => ?_) called i
  obtain ⟨_, mapped, target⟩ := builtCode declaration declared member
  exact target.calleeRun transport mono run.1
    (refines below lt (fun i _ _ _ _ _ called => runs called i) i declaration declared member value
      mapped _ _ _ _ run)
    (closureHeap i) (silent i (below + 1))

end Runs

/-- **The calls of closures are runs at every depth, inside every root frame**:
`calleesRun_gradedCalls` where the calls of the functions outside `built` are those of one relation
`call`, whose calls are runs at `good i` in every runtime of `runtimes i` (`arguments`). -/
theorem calleesRun_nestedCalls {ι : Sort _} {program : CheckedProgram}
    {base : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {primitives : CertiLean.Runtime.Primitives} {globals : GlobalInfo} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {built : List Name}
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {good : ι → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (closureHeap :
      ∀ i ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄, good i allocation state memory →
          EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    {runtimes : ι → Nat → Concrete.Runtime.Interface}
    (silent :
      ∀ i depth, ∀ trace : (runtimes i depth).Trace, trace = (runtimes i depth).emptyTrace)
    (arguments :
      ∀ i depth,
        ArgumentClosuresRun program (runtimes i depth) projectionIds code call [good i] built)
    (builtCode : BuiltCode program base functions P code built)
    (refines :
      ∀ depth,
        (∀ i {runtime : Concrete.Runtime.Interface} (reserved : Block → Prop)
            (rootMemory : Memory.State) (returnType : Expr)
            (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
            (rootAllocation : BlockAllocation),
          CalleesRunWith program (runtimes i depth) projectionIds code
            (nestedCalls primitives globals P built call depth)
            [good i, RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals
              rootAllocation]) →
          ∀ i, ∀ declaration ∈ P, declaration.name ∈ built →
            ∀ {body : Code .impure}, declaration.value = .code body →
              ∀ {function : Clight.Function}, functions declaration.name = some function →
                ∀ values state entryState result bodyState,
                  ParametersTyped declaration.params.toList values →
                  bindParams
                      (CertiLean.Runtime.model
                        ((primitives.withApplyClosure
                          (MatchedApplyClosure
                            (nestedCalls primitives globals P built call depth))).closeCallsAt
                              globals P))
                      declaration.params.toList values (Source.Model.enter state) =
                    some entryState →
                  Exec
                      (CertiLean.Runtime.model
                        ((primitives.withApplyClosure
                          (MatchedApplyClosure
                            (nestedCalls primitives globals P built call depth))).closeCallsAt
                              globals P))
                      .empty entryState body (.returned result bodyState) →
                  ClightCallRunAtWarm (WithCounts 0 (good i)) warm program
                    (runtimes i (depth + 1)) projectionIds function
                    (GeneratedValueType · declaration.type)
                    (nonvoidEntries declaration.params.toList values) state
                    (Source.Model.leave state bodyState) result) :
    ∀ depth i {runtime : Concrete.Runtime.Interface} (reserved : Block → Prop)
      (rootMemory : Memory.State) (returnType : Expr)
      (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (rootAllocation : BlockAllocation),
      CalleesRunWith program (runtimes i depth) projectionIds code
        (nestedCalls primitives globals P built call depth)
        [good i, RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals
          rootAllocation] := by
  exact fun depth i _ reserved rootMemory returnType targetLocals rootAllocation _ _ _ _ _ called =>
    calleesRun_gradedCalls transport mono closureHeap silent builtCode
      (fun below _ i _ _ _ _ _ called _ _ _ _ _ _ =>
        CalleesRunWith.within (arguments i below) _ _ _ _ _ called)
      (fun below _ runs i declaration declared member _ value _ mapped values state _ result
          ⟨typed, entryState, bodyState, bound, execution, final⟩ =>
        final ▸ refines below
          (fun i _ reserved rootMemory returnType targetLocals rootAllocation _ _ _ _ _ called =>
            runs i called _ reserved rootMemory returnType targetLocals rootAllocation)
          i declaration declared member value mapped values state entryState result bodyState typed
          bound execution)
      i called _ reserved rootMemory returnType targetLocals rootAllocation

end CertiLean.EndToEnd.Closing
