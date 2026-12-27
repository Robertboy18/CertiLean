/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.PathCalls
public import CertiLean.Simulation.Contract.Knot
public import CertiLean.Source.Ownership.Enter
public import CertiLean.Source.Readback

/-! # Wrappers that forward to an owned closure body

`ClosureEntryPre` collects the source conditions on the arguments of a call of an owned closure
body: ready kept arguments, count room, tag discriminants of tagged arguments, shared values and
parameter spines. `ModuleEntryClosureSpinesRefinesTo.closedCall` and `.callsRefineAt` turn the body
claim `ModuleEntryClosureSpinesRefinesTo` into a call claim for the calls described by
`ClosureEntryCalls`. These theorems and the wrapper theorems below assume that the callee is a
member of `P` with a code body and not a primitive, and that the names of `P` are distinct.
`NoFurtherCalls` holds for code whose lets contain no `.fap`, and
`ForwardScalars` is a prefix of scalar constructor lets before the forwarding call.
`ModuleEntryClosureSpinesRefinesTo.wrapperThen` proves `ClightCallRunAt` with the counts and the
closure heap relation for a certified wrapper whose body is such a prefix, one call of the member
on the evaluated arguments and a suffix with `NoFurtherCalls`, assuming `ClosureEntryPre` on the
forwarded values; `.wrapperScalars` is the case of a returning suffix and `.wrapper` the case of a
returning suffix without prefix.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The source conditions on a call of an owned closure body. The caller checks
these on the values before binding parameters, including the erased entries. -/
def ClosureEntryPre (params : List (Param .impure)) (keep tagged shared : Param .impure → Bool)
    (spines : List (FVarId × List Nat)) (room : Nat) (closures : Bool)
    (arguments : List CertiLean.Runtime.Value) (state : CertiLean.Runtime.State) : Prop :=
  CertiLean.Runtime.ArgumentsReady (keptArguments keep params arguments) state closures ∧
  CountsFit room state ∧
  (∀ value ∈ keptArguments tagged params arguments, ObjectTagDiscriminant state value) ∧
  CertiLean.Runtime.SharedValues (keptArguments shared params arguments) state ∧
  ParametersSpines spines state params arguments

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
  {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
  {body : Code .impure} {code : Name → Value} {keep tagged shared : Param .impure → Bool}
  {spines : List (FVarId × List Nat)} {room : Nat} {closures : Bool}
  {applyClosure :
    CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

variable {wide : Bool}

/-- Turn a body certificate into a call certificate, including recursive bodies.
Invert the outer call only. The callee's proof already covers its recursive calls.
The caller keeps all its locals, and the C call takes only non-void arguments. -/
theorem ModulePathRuns.closedCall
    (claim : ModulePathRuns wide program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure)
    (member : declaration ∈ P) (nodup : (P.map (·.name)).Nodup)
    (value : declaration.value = .code body)
    (notExtern : declaration.name ∉ Source.primNames)
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (call : ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P).call
      declaration.name arguments state finalState result)
    (typed : ParametersTyped declaration.params.toList arguments) :
    (∀ id, finalState.read id = state.read id) ∧
      (PathPre wide declaration.params.toList keep tagged shared spines room closures
        arguments state →
      ClightCallRunAt (WithCounts 0 fun allocation source memory =>
          EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
        program runtime projectionIds function (GeneratedValueType · declaration.type)
        (nonvoidEntries declaration.params.toList arguments) state finalState result) := by
  rcases Source.closedCall_cases call with
    primitive | ⟨d, mem, named, actual, hv, entryState, bodyState, binding, execution, rfl⟩
  · exact (notExtern (Source.Model.Prim.mem_primNames primitive)).elim
  obtain rfl := Source.eq_of_mem_of_name_eq nodup mem member named
  cases value.symm.trans hv
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨ready, fits, tags, sharedValues, spined⟩
  exact claim arguments state entryState result bodyState ready fits tags sharedValues spined typed
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
      ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P).call _ _ _).trans
      binding) execution

/-- Turn a body certificate into a call certificate, including recursive bodies.
Invert the outer call only. The callee's proof already covers its recursive calls.
The caller keeps all its locals, and the C call takes only non-void arguments. -/
theorem ModuleEntryClosureSpinesRefinesTo.closedCall
    (claim : ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure)
    (member : declaration ∈ P) (nodup : (P.map (·.name)).Nodup)
    (value : declaration.value = .code body)
    (notExtern : declaration.name ∉ Source.primNames)
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (call : ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P).call
      declaration.name arguments state finalState result)
    (typed : ParametersTyped declaration.params.toList arguments) :
    (∀ id, finalState.read id = state.read id) ∧
      (ClosureEntryPre declaration.params.toList keep tagged shared spines room closures
        arguments state →
      ClightCallRunAt (WithCounts 0 fun allocation source memory =>
          EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
        program runtime projectionIds function (GeneratedValueType · declaration.type)
        (nonvoidEntries declaration.params.toList arguments) state finalState result) :=
  ModulePathRuns.closedCall (wide := false) claim member nodup value notExtern call typed

/-- Restrict only the wrapper's direct call. Recursive calls inside the callee
retain the complete closed-call semantics of the module. -/
def ClosureEntryCalls (globals : GlobalInfo) (P : List (Decl .impure))
    (declaration : Decl .impure) (keep tagged shared : Param .impure → Bool)
    (spines : List (FVarId × List Nat)) (room : Nat) (closures : Bool)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (name : Name) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P).call
    name arguments state finalState result ∧ name = declaration.name ∧
  ClosureEntryPre declaration.params.toList keep tagged shared spines room closures arguments state

/-- Supply both call interfaces needed by a wrapper. The declared parameter mask
relates the full argument list to the C list, even when type parameters disappear. -/
theorem ModulePathRuns.callsRefineAt
    (claim : ModulePathRuns wide program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure)
    (member : declaration ∈ P) (nodup : (P.map (·.name)).Nodup)
    (value : declaration.value = .code body)
    (notExtern : declaration.name ∉ Source.primNames)
    {functions : Name → Option Clight.Function}
    (lookup : functions declaration.name = some function)
    (arity : (declaration.params.toList.filter (!·.type.isVoid)).length =
      function.parameters.length) :
    let good := WithCounts 0 fun allocation source memory =>
      EmbeddedClosureHeapRelation allocation.embedding code source.heap memory
    let calls := PathCalls wide globals P declaration keep tagged shared spines room closures
      applyClosure
    CallsRefineAt good program runtime projectionIds P functions calls ∧
      CallsRefineWith (fun name =>
        EntriesRun (ClightCallRunAt good program runtime projectionIds) P name)
        P functions calls := by
  have run : ∀ name arguments state finalState result,
      typedCalls P (PathCalls wide globals P declaration keep tagged shared spines room closures
        applyClosure) name arguments state finalState result →
      ∀ target, functions name = some target →
        (∀ id, finalState.read id = state.read id) ∧
        name = declaration.name ∧ target = function ∧
        declaration.params.toList.length = arguments.length ∧
        ClightCallRunAt (WithCounts 0 fun allocation source memory =>
          EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
          program runtime projectionIds target (ModuleResultTyped P name)
          (nonvoidEntries declaration.params.toList arguments) state finalState result := by
    rintro _ arguments state finalState result ⟨typed, call, rfl, pre⟩ target mapped
    cases Option.some.inj (lookup.symm.trans mapped)
    have types := typed _ member rfl
    obtain ⟨reads, ran⟩ := claim.closedCall member nodup value notExtern call types
    exact ⟨reads, rfl, rfl, types.length_eq, ClightCallRunAt.mono
      (fun t _ => ⟨_, member, rfl, t⟩) (ran pre)⟩
  constructor
  · intro name args s s' v called target mapped
    obtain ⟨reads, _, rfl, len, ran⟩ := run name args s s' v called target mapped
    exact ⟨reads, ClightCallRunAt.allArguments len arity ran⟩
  · intro name args s s' v called target mapped
    obtain ⟨reads, eq, _, _, ran⟩ := run name args s s' v called target mapped
    exact ⟨reads, .inl ⟨_, member, eq.symm, ran⟩⟩

/-- Supply both call interfaces needed by a wrapper. The declared parameter mask
relates the full argument list to the C list, even when type parameters disappear. -/
theorem ModuleEntryClosureSpinesRefinesTo.callsRefineAt
    (claim : ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure)
    (member : declaration ∈ P) (nodup : (P.map (·.name)).Nodup)
    (value : declaration.value = .code body)
    (notExtern : declaration.name ∉ Source.primNames)
    {functions : Name → Option Clight.Function}
    (lookup : functions declaration.name = some function)
    (arity : (declaration.params.toList.filter (!·.type.isVoid)).length =
      function.parameters.length) :
    let good := WithCounts 0 fun allocation source memory =>
      EmbeddedClosureHeapRelation allocation.embedding code source.heap memory
    let calls := ClosureEntryCalls globals P declaration keep tagged shared spines room closures
      applyClosure
    CallsRefineAt good program runtime projectionIds P functions calls ∧
      CallsRefineWith (fun name =>
        EntriesRun (ClightCallRunAt good program runtime projectionIds) P name)
        P functions calls :=
  ModulePathRuns.callsRefineAt (wide := false) claim member nodup value notExtern lookup arity

open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Simulation.Concrete.Heap

/-- Compute the forwarded values in call order, including repeated and erased
arguments. Only the wrapper's parameter bindings are visible in the fresh frame. -/
def forwardedArguments (primitives : CertiLean.Runtime.Primitives)
    (params : List (Param .impure)) (arguments : List CertiLean.Runtime.Value)
    (state : CertiLean.Runtime.State) (args : List (Arg .impure)) :
    Option (List CertiLean.Runtime.Value) := do
  let rt := CertiLean.Runtime.model primitives
  let entry ← bindParams rt params arguments (Source.Model.enter state)
  Source.Readback.evalArgs? rt entry args

/-- Discharge the wrapper's evaluation premise by checking the argument order
and the callee conditions once in the caller's heap. Binding changes only locals. -/
theorem ClosureEntryPre.forwarded {primitives : CertiLean.Runtime.Primitives}
    {params callee : List (Param .impure)} {arguments forwarded : List CertiLean.Runtime.Value}
    {state entry : CertiLean.Runtime.State} {args : List (Arg .impure)}
    {keep tagged shared : Param .impure → Bool} {spines : List (FVarId × List Nat)}
    {room : Nat} {closures : Bool}
    (pre : ClosureEntryPre callee keep tagged shared spines room closures forwarded state)
    (bound : bindParams (CertiLean.Runtime.model primitives) params arguments
      (Source.Model.enter state) = some entry)
    (order : forwardedArguments primitives params arguments state args = some forwarded) :
    ∀ values, EvalArgs (CertiLean.Runtime.model primitives) entry args values →
      ClosureEntryPre callee keep tagged shared spines room closures values entry := by
  intro values evaluated
  have read := Source.Readback.evalArgs?_of_evalArgs evaluated
  unfold forwardedArguments at order
  dsimp only at order
  rw [bound] at order
  cases Option.some.inj (read.symm.trans order)
  obtain ⟨owned, fits, tags, sharing, shapes⟩ := pre
  have frame : entry.heap = state.heap ∧ entry.next = state.next :=
    CertiLean.Runtime.State.heap_next_of_bindParams (state := Source.Model.enter state) bound
  exact ⟨owned.of_heap_eq frame.1 frame.2,
    fun a o h => fits a o (frame.1 ▸ h),
    fun v h => (tags v h).of_heap_eq frame.1, sharing.of_heap_eq frame.1,
    fun p v h i hi => (shapes p v h i hi).of_heap_eq frame.1⟩

open Source.Ownership.Invariant

/-- No direct call occurs after the forwarding call, including in nested branches. -/
def NoFurtherCalls := LetsHold (fun d => ∀ f args, d.value = .fap f args → False)

/-- Returning a local makes no calls. -/
theorem NoFurtherCalls.ret (x : FVarId) : NoFurtherCalls (.return x) := by
  simp only [NoFurtherCalls, LetsHold]

/-- Constructing a result from the returned local and other fields needs no direct call. -/
theorem NoFurtherCalls.pack (d : LetDecl .impure) (i : CtorInfo) (xs : Array (Arg .impure))
    (h : d.value = .ctor i xs) {k : Code .impure} (tail : NoFurtherCalls k) :
    NoFurtherCalls (.let d k) := by
  unfold NoFurtherCalls
  rw [LetsHold]
  exact ⟨(fun _ _ eq => nomatch h.symm.trans eq), tail⟩

/-- A continuation without direct calls runs unchanged under any replacement call relation.
Restrict its calls to the empty relation, then use monotonicity. -/
theorem NoFurtherCalls.run {rt : RuntimeModel} {s t : rt.State} {v : rt.Value}
    {k : Code .impure} (free : NoFurtherCalls k) (c : Source.CallRel rt)
    (run : Exec rt .empty s k (.returned v t)) :
    Exec (Source.withCall rt c) .empty s k (.returned v t) :=
  Source.exec_mono (rt := Source.withCall rt fun f vs s t v => rt.call f vs s t v ∧ False)
    (c := c) (fun _ _ _ _ _ h => h.2.elim)
    (exec_restrict (S := fun _ => False) run (fun _ _ h => nomatch h) free)

/-- Restrict the single direct call to its checked argument paths. -/
theorem exec_pathCalls
    {decl : LetDecl .impure} {args : Array (Arg .impure)} {suffix : Code .impure}
    (free : NoFurtherCalls suffix)
    {state bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (value : decl.value = .fap declaration.name args)
    (pre : ∀ values, EvalArgs (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        state args.toList values →
      PathPre wide declaration.params.toList keep tagged shared spines room closures values state)
    (execution : Exec (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty state (.let decl suffix) (.returned result bodyState)) :
    Exec (Source.withCall (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
      (PathCalls wide globals P declaration keep tagged shared spines room closures applyClosure))
      .empty state (.let decl suffix) (.returned result bodyState) := by
  obtain ⟨state', called, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).1 execution
  rw [value] at evaluation
  obtain ⟨_, evaluated, call⟩ := Source.evalLet_fap_inv evaluation
  refine (Exec.let_iff _ _ _ _ _ _).2 ⟨state', called, ?_, free.run
    (rt := CertiLean.Runtime.model
      ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
    (PathCalls wide globals P declaration keep tagged shared spines room closures applyClosure) next⟩
  rw [value]
  exact .fullApply
    (Source.evalArgs_withCall (rt := CertiLean.Runtime.model
      ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P)) evaluated)
    ⟨call, rfl, pre _ evaluated⟩
/-- Restrict the forwarding call and transfer its call-free continuation intact. -/
theorem exec_closureEntryCalls_of_continuation
    {decl : LetDecl .impure} {args : Array (Arg .impure)} {suffix : Code .impure}
    (free : NoFurtherCalls suffix)
    {state bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (value : decl.value = .fap declaration.name args)
    (pre : ∀ values, EvalArgs (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        state args.toList values →
      ClosureEntryPre declaration.params.toList keep tagged shared spines room closures values state)
    (execution : Exec (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty state (.let decl suffix) (.returned result bodyState)) :
    Exec (Source.withCall (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
      (ClosureEntryCalls globals P declaration keep tagged shared spines room closures applyClosure))
      .empty state (.let decl suffix) (.returned result bodyState) :=
  exec_pathCalls (wide := false) free value pre execution

/-- A forwarding function has just one direct call. Restrict that call to the
callee's source conditions, leaving the returned local and all other steps intact. -/
theorem exec_closureEntryCalls_of_wrapper
    {decl : LetDecl .impure} {args : Array (Arg .impure)} {x : FVarId}
    {state bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (value : decl.value = .fap declaration.name args)
    (pre : ∀ values, EvalArgs (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        state args.toList values →
      ClosureEntryPre declaration.params.toList keep tagged shared spines room closures values state)
    (execution : Exec (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty state (.let decl (.return x)) (.returned result bodyState)) :
    Exec (Source.withCall (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
      (ClosureEntryCalls globals P declaration keep tagged shared spines room closures applyClosure))
      .empty state (.let decl (.return x)) (.returned result bodyState) :=
  exec_closureEntryCalls_of_continuation (.ret x) value pre execution

/-- A sequence of scalar constructors which supply initial arguments for a loop.
Each step writes the constructor index without allocating a heap object. -/
inductive ForwardScalars where
  | done
  | step (d : LetDecl .impure) (info : CtorInfo) (args : Array (Arg .impure))
      (value : d.value = .ctor info args) (scalar : info.isScalar = true) (rest : ForwardScalars)

/-- Reconstruct the complete wrapper for the checked source and emitted body. -/
def ForwardScalars.wrap : ForwardScalars → Code .impure → Code .impure
  | .done, body => body
  | .step d _ _ _ _ rest, body => .let d (rest.wrap body)

/-- Read the eventual call in the frame that contains all initialized locals. -/
def ForwardScalars.frame : ForwardScalars → CertiLean.Runtime.State → CertiLean.Runtime.State
  | .done, state => state
  | .step d info _ _ _ rest, state => rest.frame (state.write d.fvarId (.tagged info.cidx))

/-- The scalar writes leave the heap and allocation cursor untouched. -/
theorem ForwardScalars.heap_next (init : ForwardScalars) (state : CertiLean.Runtime.State) :
    (init.frame state).heap = state.heap ∧ (init.frame state).next = state.next := by
  induction init generalizing state with
  | done => exact ⟨rfl, rfl⟩
  | step d info _ _ _ _ ih => exact ih (state.write d.fvarId (.tagged info.cidx))

/-- Reproduce scalar writes before checking the paths of the forwarded arguments. -/
theorem ForwardScalars.restrictPaths (init : ForwardScalars)
    {decl : LetDecl .impure} {args : Array (Arg .impure)} {suffix : Code .impure}
    (free : NoFurtherCalls suffix)
    {state bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (value : decl.value = .fap declaration.name args)
    (pre : ∀ values, EvalArgs (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        (init.frame state) args.toList values →
      PathPre wide declaration.params.toList keep tagged shared spines room closures values (init.frame state))
    (execution : Exec (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty state (init.wrap (.let decl suffix)) (.returned result bodyState)) :
    Exec (Source.withCall (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
      (PathCalls wide globals P declaration keep tagged shared spines room closures applyClosure))
      .empty state (init.wrap (.let decl suffix)) (.returned result bodyState) := by
  induction init generalizing state with
  | done => exact exec_pathCalls free value pre execution
  | step d info fields shape scalar rest ih =>
      obtain ⟨later, written, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).1 execution
      rw [shape] at evaluation
      obtain ⟨values, read, alloc⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
      obtain ⟨same, boxed⟩ := (CertiLean.Runtime.ConstructorAllocation.scalar_iff scalar).mp alloc
      subst later written
      refine (Exec.let_iff _ _ _ _ _ _).2 ⟨state, .tagged info.cidx, ?_,
        ih (state := state.write d.fvarId (.tagged info.cidx)) pre next⟩
      rw [shape]
      exact (EvalLet.constructor_iff _ _ _ _ _ _ _).mpr ⟨values,
        Source.evalArgs_withCall (rt := CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P)) read, alloc⟩
/-- Replay the scalar writes in the model with restricted calls. The only call occurs
after those writes, so its arguments are evaluated in the resulting frame. -/
theorem ForwardScalars.restrictThen (init : ForwardScalars)
    {decl : LetDecl .impure} {args : Array (Arg .impure)} {suffix : Code .impure}
    (free : NoFurtherCalls suffix)
    {state bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (value : decl.value = .fap declaration.name args)
    (pre : ∀ values, EvalArgs (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        (init.frame state) args.toList values →
      ClosureEntryPre declaration.params.toList keep tagged shared spines room closures values (init.frame state))
    (execution : Exec (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty state (init.wrap (.let decl suffix)) (.returned result bodyState)) :
    Exec (Source.withCall (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
      (ClosureEntryCalls globals P declaration keep tagged shared spines room closures applyClosure))
      .empty state (init.wrap (.let decl suffix)) (.returned result bodyState) :=
  init.restrictPaths (wide := false) free value pre execution

/-- Replay the scalar writes in the model with restricted calls. The only call occurs
after those writes, so its arguments are evaluated in the resulting frame. -/
theorem ForwardScalars.restrict (init : ForwardScalars)
    {decl : LetDecl .impure} {args : Array (Arg .impure)} {x : FVarId}
    {state bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (value : decl.value = .fap declaration.name args)
    (pre : ∀ values, EvalArgs (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        (init.frame state) args.toList values →
      ClosureEntryPre declaration.params.toList keep tagged shared spines room closures values (init.frame state))
    (execution : Exec (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty state (init.wrap (.let decl (.return x))) (.returned result bodyState)) :
    Exec (Source.withCall (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
      (ClosureEntryCalls globals P declaration keep tagged shared spines room closures applyClosure))
      .empty state (init.wrap (.let decl (.return x))) (.returned result bodyState) :=
  init.restrictThen (.ret x) value pre execution

/-- Simulate a forwarding caller from the path-sensitive call claim. -/
theorem ModulePathRuns.wrapperPaths (init : ForwardScalars)
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified : Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
    (claim : ModulePathRuns wide program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure)
    (member : declaration ∈ P) (nodup : (P.map (·.name)).Nodup)
    (value : declaration.value = .code body)
    (notExtern : declaration.name ∉ Source.primNames)
    {functions : Name → Option Clight.Function}
    (lookup : functions declaration.name = some function)
    (arity : (declaration.params.toList.filter (!·.type.isVoid)).length =
      function.parameters.length)
    (checked : program.input = certified.program)
    (top : GeneratedCallee program runtime)
    (base : top.baseContext = resolved.context runtimeBoundary)
    (pointers : ∀ {f : Name} {info : Direct.FunctionInfo}
      (source : PartialApplicationSourceFunction top.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero)
    (ready : CalleeBodyReady certified program runtime projectionIds P
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
      functions top top.code)
    {decl : LetDecl .impure} {args : Array (Arg .impure)} {suffix : Code .impure}
    (free : NoFurtherCalls suffix)
    (shape : top.code = init.wrap (.let decl suffix))
    (target : decl.value = .fap declaration.name args)
    {arguments : List CertiLean.Runtime.Value} {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (bound : bindParams (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      top.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    {forwarded : List CertiLean.Runtime.Value}
    (order : Source.Readback.evalArgs? (CertiLean.Runtime.model
      ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      (init.frame entryState) args.toList = some forwarded)
    (pre : PathPre wide declaration.params.toList keep tagged shared spines room closures
      forwarded state)
    (execution : Exec (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entryState top.code (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      program runtime projectionIds top.lowered.function
      (GeneratedValueType · top.declaration.type)
      (nonvoidEntries top.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  let prim := (Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals
  let R := PathCalls wide globals P declaration keep tagged shared spines room closures applyClosure
  have refined := claim.callsRefineAt member nodup value notExtern lookup arity
  rw [shape] at execution
  have restricted := init.restrictPaths free target (by
    intro values evaluated
    cases Option.some.inj ((Source.Readback.evalArgs?_of_evalArgs evaluated).symm.trans order)
    obtain ⟨owned, fits, tags, sharing, shapes⟩ := pre
    have frame : entryState.heap = state.heap ∧ entryState.next = state.next :=
      CertiLean.Runtime.State.heap_next_of_bindParams (state := Source.Model.enter state) bound
    have heap := (init.heap_next entryState).1.trans frame.1
    have cursor := (init.heap_next entryState).2.trans frame.2
    exact ⟨owned.of_heap_eq heap cursor,
      fun a o h => fits a o (heap ▸ h),
      fun v h => (tags v h).of_heap_eq heap, sharing.of_heap_eq heap,
      fun p v h i hi => (shapes p v h i hi).of_heap_eq heap⟩) execution
  rw [← shape] at restricted
  have binding := (Source.bindParams_withCall (rt := CertiLean.Runtime.model prim) R _ _ _).trans
    ((Source.bindParams_withCall (rt := CertiLean.Runtime.model prim)
      ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P).call _ _ _).symm.trans
      bound)
  exact CountedClightCallRunAbove.clightCallRunAt
    (CountedClightCallRunAboveTo.of_closureCountedRecursiveAt top (fun _ _ _ => True)
      (primitives := { prim with call := R }) (fact := fun _ => True)
      (fun _ _ _ _ _ => by
        unfold ClosureCountedRecursive ClosureCountedRecursiveWith
        exact BodyReadyWith.closureReturnAt (primitives := prim) (R := R)
          checked base (fun _ _ _ _ _ called => called.1) refined.1 (fun _ _ => refined.2)
          pointers (counted := false) ready (calls := false) nofun nofun top.returnTypesReady)
      binding
      (SourceStateTyped.of_bindParams top.parameterTypes typed
        (SourceStateTyped.enter top.directContext state) bound)
      trivial restricted)

section

variable (init : ForwardScalars) {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified : Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
    (claim : ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure)
    (member : declaration ∈ P) (nodup : (P.map (·.name)).Nodup)
    (value : declaration.value = .code body) (notExtern : declaration.name ∉ Source.primNames)
    {functions : Name → Option Clight.Function}
    (lookup : functions declaration.name = some function)
    (arity : (declaration.params.toList.filter (!·.type.isVoid)).length =
      function.parameters.length) (checked : program.input = certified.program)
    (top : GeneratedCallee program runtime)
    (base : top.baseContext = resolved.context runtimeBoundary)
    (pointers : ∀ {f : Name} {info : Direct.FunctionInfo}
      (source : PartialApplicationSourceFunction top.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero)
    (ready : CalleeBodyReady certified program runtime projectionIds P
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
      functions top top.code) {decl : LetDecl .impure} {args : Array (Arg .impure)}

include moduleName declarationNames output resolved runtimeBoundary runtimeHeader main certified
    claim member nodup value notExtern functions lookup arity checked top base pointers ready
    decl args

/-- A certified forwarding body can call an owned closure loop. The call consumes
exactly the evaluated argument list, so wrappers may omit or reorder parameters.
The resulting wrapper call returns both the counts and the closure blocks. -/
theorem ModuleEntryClosureSpinesRefinesTo.wrapperThen
    {suffix : Code .impure}
    (free : NoFurtherCalls suffix)
    (shape : top.code = init.wrap (.let decl suffix))
    (target : decl.value = .fap declaration.name args)
    {arguments : List CertiLean.Runtime.Value} {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (bound : bindParams (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      top.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    {forwarded : List CertiLean.Runtime.Value}
    (order : Source.Readback.evalArgs? (CertiLean.Runtime.model
      ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      (init.frame entryState) args.toList = some forwarded)
    (pre : ClosureEntryPre declaration.params.toList keep tagged shared spines room closures
      forwarded state)
    (execution : Exec (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entryState top.code (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      program runtime projectionIds top.lowered.function
      (GeneratedValueType · top.declaration.type)
      (nonvoidEntries top.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  ModulePathRuns.wrapperPaths (wide := false) init claim member nodup value notExtern lookup
    arity checked top base pointers ready free shape target typed bound order pre execution

/-- A certified forwarding body can call an owned closure loop. The call consumes
exactly the evaluated argument list, so wrappers may omit or reorder parameters.
The resulting wrapper call returns both the counts and the closure blocks. -/
theorem ModuleEntryClosureSpinesRefinesTo.wrapperScalars {x : FVarId} :
    type_of% (claim.wrapperThen (decl := decl) (args := args) init member nodup value
        notExtern lookup arity checked top base pointers ready (.ret x)) :=
  claim.wrapperThen (decl := decl) (args := args) init member nodup value
    notExtern lookup arity checked top base pointers ready (.ret x)

/-- A certified forwarding body can call an owned closure loop. The call consumes
exactly the evaluated argument list, so wrappers may omit or reorder parameters.
The resulting wrapper call returns both the counts and the closure blocks. -/
theorem ModuleEntryClosureSpinesRefinesTo.wrapper
    {x : FVarId}
    (shape : top.code = .let decl (.return x))
    (target : decl.value = .fap declaration.name args)
    {arguments : List CertiLean.Runtime.Value} {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (bound : bindParams (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      top.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    {forwarded : List CertiLean.Runtime.Value}
    (order : forwardedArguments
      ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P)
      top.declaration.params.toList arguments state args.toList = some forwarded)
    (pre : ClosureEntryPre declaration.params.toList keep tagged shared spines room closures
      forwarded state)
    (execution : Exec (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entryState top.code (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 fun allocation source memory =>
        EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
      program runtime projectionIds top.lowered.function
      (GeneratedValueType · top.declaration.type)
      (nonvoidEntries top.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  unfold forwardedArguments at order
  dsimp only at order
  rw [bound] at order
  exact claim.wrapperScalars .done member nodup value notExtern lookup arity checked top base
    pointers ready shape target typed bound order pre execution

end

end CertiLean.EndToEnd
