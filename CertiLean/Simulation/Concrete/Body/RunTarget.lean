/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.RunValidate
public import CertiLean.Simulation.Concrete.Call.HeapBelow
public import CertiLean.Simulation.Concrete.Heap.Run.Keeps
public import CertiLean.Simulation.Concrete.Heap.Run.Persistent

/-!
# Body runs as call relations of the run check

`RunCallTarget.bodyRuns primitives declaration code`: the source runs of the body `code` of
`declaration` (bind the parameters in a fresh frame, execute, restore the caller's locals), the
call relation of a call target of the run check for a function of the module. For every program
and every such function:

* `RunCallTarget.closed_covers`: in the closed model `base.closeCallsAt globals P` of a list of
  declarations with distinct names, every call at the name of a member of `P` that the base
  primitives answer only on no arguments is a body run;
* `RunCallTarget.bodyRuns_callRun`: a body run of a generated function whose body passes the run
  check is a counted run of its Clight function;
* `RunCallTarget.bodyRuns_persistentWith`: a body run keeps every persistent value persistent
  from a heap below its next address when every execution of the body does;
  `RunCallTarget.bodyRuns_persistent` is its instance at a body with `LocalsRunReady` (in the
  closed model of every module by `closeCallsAt_heapBelowNext`);
* `RunCallTarget.bodyRuns_keepsWith`: the body runs keep the caller's frame
  (`Runtime.RunCallsKeep`) when every execution of the body from ready owned parameters does;
  `RunCallTarget.bodyRuns_keeps` is its instance at a body with a strict `LocalsRunReady` on the
  parameters from `headroom` to `finalHeadroom`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean CertiLean.EmitC CertiLean.EmitC.Simulation

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- The body runs of `declaration` on `code` in the model of `primitives`, at its name. -/
def RunCallTarget.bodyRuns (primitives : CertiLean.Runtime.Primitives)
    (declaration : Decl .impure) (code : Code .impure) :
    Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop :=
  fun name values state finalState result =>
    name = declaration.name ∧ ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model primitives) declaration.params.toList values
          (Source.Model.enter state) = some entryState ∧
        Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState code
          (.returned result bodyState) ∧
        finalState = Source.Model.leave state bodyState

/-- Two members of a list of declarations with distinct names that have the same name are
equal. -/
theorem eq_of_name_eq :
    ∀ {P : List (Decl .impure)}, (P.map (·.name)).Nodup →
      ∀ {a b : Decl .impure}, a ∈ P → b ∈ P → a.name = b.name → a = b
  | [], _, _, _, member, _, _ => nomatch member
  | head :: rest, nodup, a, b, aMember, bMember, named => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp aMember with rfl | aRest <;>
      rcases List.mem_cons.mp bMember with rfl | bRest
    · rfl
    · exact absurd (named ▸ List.mem_map_of_mem bRest) nodup.1
    · exact absurd (named.symm ▸ List.mem_map_of_mem aRest) nodup.1
    · exact eq_of_name_eq nodup.2 aRest bRest named

/-- Every closed call at the name of a declaration of `P` with distinct names whose name the base
primitives answer only on no arguments is a body run of the declaration. -/
theorem RunCallTarget.closed_covers {globals : GlobalInfo} {P : List (Decl .impure)}
    {base : CertiLean.Runtime.Primitives} {declaration : Decl .impure} {code : Code .impure}
    (member : declaration ∈ P) (value : declaration.value = .code code)
    (namesNodup : (P.map (·.name)).Nodup)
    (notPrimitive :
      ∀ {values state finalState result},
        base.call declaration.name values state finalState result → values = [])
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (called :
      (base.closeCallsAt globals P).call declaration.name values state finalState result) :
    values = [] ∨
      RunCallTarget.bodyRuns (base.closeCallsAt globals P) declaration code declaration.name
        values state finalState result := by
  rcases Source.closedCall_cases called with
    primitive | ⟨d, dMember, named, body, bodyValue, entryState, bodyState, bound, execution, rfl⟩
  · exact .inl (notPrimitive primitive)
  · have same : d = declaration := eq_of_name_eq namesNodup dMember member named
    subst same
    cases value.symm.trans bodyValue
    refine .inr ⟨rfl, entryState, bodyState, ?_, execution, rfl⟩
    exact (Source.bindParams_withCall
      (rt := CertiLean.Runtime.model (base.withPartialApply globals))
      (base.closeCallsAt globals P).call _ _ _).trans bound

/-- Every body run of a generated function whose body passes the run check on its parameters from
`headroom` to `finalHeadroom` is a counted run of its Clight function from `headroom` to
`finalHeadroom` from `CountedArgumentsReady` arguments of its parameter types
(`BodyProfile.checkRun_countedClightCallReturn`, `CountedClightCallReturn.callRun`). -/
theorem RunCallTarget.bodyRuns_callRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {callee : GeneratedCallee program runtime}
    {runCalls : List (RunCallTarget program runtime projectionIds primitives)}
    {strict : Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))}
    {witness : BodyWitness} {headroom finalHeadroom : Nat}
    (checked :
      profile.checkRun release decHeader callee [] [] runCalls strict finalHeadroom witness
        headroom (callee.declaration.params.toList.map Param.fvarId) [] callee.code = true)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (globals : globalsAbsent program callee.lowered.function = true)
    {name : Name} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (called :
      RunCallTarget.bodyRuns primitives callee.declaration callee.code name values state
        finalState result)
    (typed : ParametersTyped callee.declaration.params.toList values)
    (entry : CertiLean.Runtime.CountedArgumentsReady values state) :
    CountedClightCallRun program runtime projectionIds callee.lowered.function
      (fun value => GeneratedValueType value callee.declaration.type) headroom finalHeadroom
      values state finalState result := by
  obtain ⟨_, _, _, bound, execution, rfl⟩ := called
  exact (BodyProfile.checkRun_countedClightCallReturn (certified := certified) checked
    checkedProgramInput baseContext_eq nodup globals entry typed bound execution).callRun

/-- **A body run keeps persistent values, from a law of its body.** Every body run of
`declaration` on `code` in the model of `primitives`, from a state whose heap lies below its next
address, keeps every persistent value persistent, when every terminating execution of `code` from
a state whose heap lies below its next address keeps every persistent value persistent (`run`):
the entry state of the run has the heap of the caller state, and the caller's state after the run
that of the body. It holds for every declaration and code. -/
theorem RunCallTarget.bodyRuns_persistentWith
    {primitives : CertiLean.Runtime.Primitives} {declaration : Decl .impure}
    {code : Code .impure}
    (run :
      ∀ {entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState code
            (.returned result bodyState) →
          entryState.HeapBelowNext →
            ∀ value, entryState.Persistent value → bodyState.Persistent value)
    {name : Name} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result value : CertiLean.Runtime.Value}
    (called :
      RunCallTarget.bodyRuns primitives declaration code name values state finalState result)
    (below : state.HeapBelowNext) (persists : state.Persistent value) :
    finalState.Persistent value := by
  obtain ⟨_, entryState, bodyState, bound, execution, rfl⟩ := called
  have entryBelow : entryState.HeapBelowNext :=
    bindParams_invariant (rt := CertiLean.Runtime.model primitives)
      CertiLean.Runtime.State.HeapBelowNext (fun _ _ _ holds => holds) bound below
  have entryPersists : entryState.Persistent value :=
    bindParams_invariant (rt := CertiLean.Runtime.model primitives)
      (fun state => CertiLean.Runtime.State.Persistent state value) (fun _ _ _ holds => holds)
      bound persists
  exact run execution entryBelow value entryPersists

/-- **A body run keeps persistent values.** Every body run of `declaration` on `code` in the
model of `primitives`, from a state whose heap lies below its next address, keeps every persistent
value persistent, when `code` has `LocalsRunReady` with no table of statics and every call of
`primitives` keeps the heap below its next address (`callBelow`; for the closed model of every
module it is `closeCallsAt_heapBelowNext`). It holds for every program, declaration and code
(`LocalsRunReady.persistent` on the entry state of the run). -/
theorem RunCallTarget.bodyRuns_persistent
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {finalHeadroom headroom : Nat}
    {owned borrowed : List FVarId} {declaration : Decl .impure} {code : Code .impure}
    {strict : Bool}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom [] [] strict headroom owned borrowed code)
    (callBelow :
      ∀ {name values state finalState result},
        primitives.call name values state finalState result →
          CertiLean.Runtime.State.HeapBelowNext state →
            CertiLean.Runtime.State.HeapBelowNext finalState)
    {name : Name} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result value : CertiLean.Runtime.Value}
    (called :
      RunCallTarget.bodyRuns primitives declaration code name values state finalState result)
    (below : state.HeapBelowNext) (persists : state.Persistent value) :
    finalState.Persistent value :=
  RunCallTarget.bodyRuns_persistentWith
    (fun execution entryBelow => (ready.persistent callBelow entryBelow execution).2) called below
    persists

/-- **A body run keeps its caller's frame, from a law of its body.** Every body run of
`declaration` on `code` in the model of `primitives` restores the caller's locals, and from
`CountedArgumentsReady` arguments beside a frame `frame`, in a state whose counts have room for
increments by `headroom`, returns a result that is `CountedArgumentsReady` beside `frame`, with
room for increments by `finalHeadroom`, when every terminating execution of `code` from a state
whose parameters, all owned, are ready (`OwnedPersistentReady`) beside a frame does (`run`); the
parameters have distinct names. It holds for every declaration and code. -/
theorem RunCallTarget.bodyRuns_keepsWith
    {primitives : CertiLean.Runtime.Primitives} {headroom finalHeadroom : Nat}
    {declaration : Decl .impure} {code : Code .impure}
    (run :
      ∀ {entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
        {frame : List CertiLean.Runtime.Value},
        CertiLean.Runtime.OwnedPersistentReady (declaration.params.toList.map Param.fvarId) []
            [] entryState →
          CertiLean.Runtime.CountedArgumentsReady
              ((declaration.params.toList.map Param.fvarId).filterMap entryState.read ++ frame)
              entryState →
            CountsFit headroom entryState →
              Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState code
                  (.returned result bodyState) →
                CertiLean.Runtime.CountedArgumentsReady (result :: frame) bodyState ∧
                  CountsFit finalHeadroom bodyState)
    (nodup : (declaration.params.toList.map fun param => param.fvarId.name).Nodup) :
    CertiLean.Runtime.RunCallsKeep (RunCallTarget.bodyRuns primitives declaration code)
      declaration.name headroom finalHeadroom := by
  intro arguments state finalState result called
  obtain ⟨_, entryState, bodyState, bound, execution, rfl⟩ := called
  refine ⟨rfl, fun frame counted fits => ?_⟩
  obtain ⟨read, heap, next, _⟩ :=
    CertiLean.Runtime.State.filterMap_read_of_bindParams nodup bound
  have entry :
      CertiLean.Runtime.CountedArgumentsReady
        ((declaration.params.toList.map Param.fvarId).filterMap entryState.read ++ frame)
        entryState := by
    rw [read]
    exact counted.of_heap_eq heap next
  obtain ⟨after, afterFits⟩ :=
    run (CertiLean.Runtime.OwnedPersistentReady.of_countedArguments entry.left) entry
      (fits.of_heap_eq heap) execution
  exact ⟨after.of_heap_eq rfl rfl, afterFits.of_heap_eq rfl⟩

/-- **A body run keeps its caller's frame.** Every body run of `declaration` on `code` in the
model of `primitives` restores the caller's locals, and from `CountedArgumentsReady` arguments
beside a frame `frame`, in a state whose counts have room for increments by `headroom`, returns a
result that is `CountedArgumentsReady` beside `frame`, with room for increments by
`finalHeadroom`: the `keeps` field of a run call target. It needs a strict `LocalsRunReady` of
`code` (every returned local owned) with no table of statics on the parameters of `declaration`
(distinct names), from `headroom` to `finalHeadroom`. It holds for every program, declaration and
code (`LocalsRunReady.keeps` on the entry state of the run). -/
theorem RunCallTarget.bodyRuns_keeps
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {headroom finalHeadroom : Nat}
    {declaration : Decl .impure} {code : Code .impure}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom [] [] true headroom (declaration.params.toList.map Param.fvarId) [] code)
    (nodup : (declaration.params.toList.map fun param => param.fvarId.name).Nodup) :
    CertiLean.Runtime.RunCallsKeep (RunCallTarget.bodyRuns primitives declaration code)
      declaration.name headroom finalHeadroom :=
  RunCallTarget.bodyRuns_keepsWith
    (fun fact frameReady fits execution => ready.keeps fact frameReady fits execution) nodup

end CertiLean.CompCert.V318.Concrete.Runtime
