/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim.Memory

/-!
# Lean source → C correctness across internal calls and functional external calls

`Source.Claim.totalCorrect_of_callFree_values` gives total correctness for a function whose body has no
call. The bodies of generated code call internal functions and also runtime functions that the
Clight1 header declares without a body, such as `lean_inc` (`RefCountRuntimeLayer`), which are
`EF_external` transitions. This module extends total correctness to a function of a set `S` closed under
calls into itself and into a set `E` of external functions whose calls are functional
(`ClightSemantics.ExternalCallsClosed` and `ClightSemantics.ExternalsFunctional` at
`clightModel program runtime` with the Clight1 entry). With no external function it is total correctness
for a set of internal functions closed under calls (`ClightSemantics.CallsClosed`, for example by
`Source.Claim.callsClosed_of_definitions`), through
`ClightSemantics.CallsClosed.externalCallsClosed`.

* `clightMemorySystem_deterministic_of_externalCallsClosed`: the executions of
  `clightMemorySystem` (outcome: the returned value and the final memory) from a call of a
  function of `S` with a call continuation are deterministic up to their end;
* `clightMemorySystem_ends_of_externalCallsSteps`: a run of a call of a function of `S` that
  returns to `stop`, rebased onto a call continuation, is an execution of `clightMemorySystem`
  that ends with its value and final memory;
* `totalCorrect_of_externalCallsClosed_memory`: the existential form over `clightMemoryRun` of a
  function of `S` gives total correctness over `clightMemorySystem`, by `ReturnsCorrectly.totalCorrect`;
* `clightSystem_deterministic_of_externalCallsClosed`, `clightSystem_ends_of_externalCallsSteps`,
  `totalCorrect_of_externalCallsClosed_values` and `totalCorrect_of_externalCallsClosed`: the same
  for `clightSystem`, whose outcome is the returned value only, through
  `clightSystem_projection`;
* `externalCallsClosed_of_definitions`: `ExternalCallsClosed` at `clightModel program runtime`
  from the function table of the program;
* `callsInto_of_resolved`, `callsInto_of_names`: the general forms, for any set of called functions in
  the place of the external ones (`ClightSemantics.CallsInto`);
* `externalCallsClosed_of_names`: the same for the internal functions named by a list `names`
  (`NamedFunctions`) with the callee predicate `namedCallee`, from the Boolean check
  `namesClosedCheck`, which the kernel evaluates, with the Boolean type equality `typeBeq`
  (`eq_of_typeBeq`, defined with the lowering state in `Runtime/Lowering/Basic.lean`).
-/

@[expose] public section

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- **Determinism across internal calls and functional external calls, with the final memory.**
When `S` is closed under calls into itself and into `E` in `clightModel program runtime` with the
Clight1 entry, the calls of the external functions of `E` are functional, and `function` is in
`S`, the executions of `clightMemorySystem program runtime function` from a call with a call
continuation are deterministic up to their end. -/
theorem clightMemorySystem_deterministic_of_externalCallsClosed {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    {function : Clight.Function} (hfunction : S function) {x : ClightCall program runtime}
    (hk : x.continuation.IsCall) :
    (clightMemorySystem program runtime function).Deterministic x := by
  have hfinal : ∀ v m, (clightMemorySystem program runtime function).Final x
      (.returning v x.continuation m) (v, m) := fun v m => by
    show _ = _
    rw [ClightSemantics.Continuation.callContinuation_of_isCall hk]
  have inv : ∀ q q', (clightMemorySystem program runtime function).Reaches x q q' →
      ClightSemantics.ExternalCallsState (Clight1FunctionEntry program runtime) S E callee
          x.continuation q →
        ClightSemantics.ExternalCallsState (Clight1FunctionEntry program runtime) S E callee
          x.continuation q' := by
    intro q q' hr
    induction hr with
    | refl => exact id
    | step hnf hstep _ ih =>
      intro hq
      obtain ⟨_, hstep⟩ := hstep
      exact ih (hq.step closed hk (fun v m h => hnf (v, m) (by rw [h]; exact hfinal v m)) hstep)
  intro q hr
  have hq := inv _ _ hr (.internal (.calling hfunction hk.callsWithinTo_self))
  refine ⟨fun hnf a b ha hb => ?_, fun y y' hy hy' => ?_⟩
  · obtain ⟨_, ha⟩ := ha
    obtain ⟨_, hb⟩ := hb
    exact (hq.step_unique (stepFunctional program runtime) functional ha hb).2
  · have h := ClightSemantics.State.returning.inj ((hy : q = _).symm.trans hy')
    exact Prod.ext h.1 h.2.2

/-- **Determinism across internal calls and functional external calls.** When `S` is closed
under calls into itself and into `E` in `clightModel program runtime` with the Clight1 entry, the
calls of the external functions of `E` are functional, and `function` is in `S`, the executions
of `clightSystem program runtime function` from a call with a call continuation are deterministic
up to their end: `clightMemorySystem_deterministic_of_externalCallsClosed` through
`clightSystem_projection`. -/
theorem clightSystem_deterministic_of_externalCallsClosed {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    {function : Clight.Function} (hfunction : S function) {x : ClightCall program runtime}
    (hk : x.continuation.IsCall) :
    (clightSystem program runtime function).Deterministic x :=
  (clightSystem_projection program runtime function).deterministic
    (clightMemorySystem_deterministic_of_externalCallsClosed closed functional hfunction hk)

/-- An execution of a call of a function of `S` that returns `v` to `stop` in the memory
`memory`, from a state of `ExternalCallsState` with the bottom `stop`, rebased onto the call
continuation of the call `x`, is an execution of `clightMemorySystem` from `x` that ends with
`(v, memory)`. -/
theorem clightMemorySystem_ends_of_externalCallsSteps {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    {function : Clight.Function} {x : ClightCall program runtime} (hk : x.continuation.IsCall)
    {q : ClightSemantics.State (clightModel program runtime)}
    (hq : ClightSemantics.ExternalCallsState (Clight1FunctionEntry program runtime) S E callee
      .stop q)
    {traces : List (clightModel program runtime).Trace} {v : Concrete.Value}
    {memory : Memory.State}
    (steps : ClightSemantics.Steps (clightModel program runtime)
      (Clight1FunctionEntry program runtime) q traces (.returning v .stop memory)) :
    (clightMemorySystem program runtime function).Ends x (q.rebase x.continuation)
      (v, memory) := by
  suffices ∀ q traces target,
      ClightSemantics.ExternalCallsState (Clight1FunctionEntry program runtime) S E callee
        .stop q →
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        q traces target → target = .returning v .stop memory →
      (clightMemorySystem program runtime function).Ends x (q.rebase x.continuation)
        (v, memory) from
    this q traces _ hq steps rfl
  intro q traces target hq steps
  induction steps with
  | refl =>
    intro htarget
    subst htarget
    refine .final ?_
    show _ = _
    rw [ClightSemantics.Continuation.callContinuation_of_isCall hk]
    rfl
  | @cons source _ _ _ _ hstep rest ih =>
    intro htarget
    have hne : ∀ v' m', source ≠ .returning v' .stop m' := by
      rintro v' m' rfl
      exact ClightSemantics.Step.not_returning_stop hstep
    have hnf : ∀ y', ¬ (clightMemorySystem program runtime function).Final x
        (source.rebase x.continuation) y' := by
      rintro y' h
      change _ = _ at h
      rw [ClightSemantics.Continuation.callContinuation_of_isCall hk] at h
      cases hq with
      | external => simp [ClightSemantics.State.rebase] at h
      | internal hq =>
        cases hq with
        | calling => simp [ClightSemantics.State.rebase] at h
        | executing => simp [ClightSemantics.State.rebase] at h
        | returning hk' call =>
          rcases hk'.eq_or_call call with rfl | ⟨result, caller, locals, temps, rest, rfl, -, -⟩
          · exact hne _ _ rfl
          · simp only [ClightSemantics.State.rebase, ClightSemantics.Continuation.rebase] at h
            exact ClightSemantics.Continuation.call_rebase_ne _ _ _ _ _
              (ClightSemantics.State.returning.inj h).2.1
    exact .step hnf ⟨_, hstep.rebase hk⟩ (ih (hq.step closed (by exact trivial) hne hstep) htarget)

/-- An execution of a call of a function of `S` that returns `v` to `stop`, from a state of
`ExternalCallsState` with the bottom `stop`, rebased onto the call continuation of the call `x`,
is an execution of `clightSystem` from `x` that ends with `v`:
`clightMemorySystem_ends_of_externalCallsSteps` through `clightSystem_projection`. -/
theorem clightSystem_ends_of_externalCallsSteps {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    {function : Clight.Function} {x : ClightCall program runtime} (hk : x.continuation.IsCall)
    {q : ClightSemantics.State (clightModel program runtime)}
    (hq : ClightSemantics.ExternalCallsState (Clight1FunctionEntry program runtime) S E callee
      .stop q)
    {traces : List (clightModel program runtime).Trace} {v : Concrete.Value}
    {memory : Memory.State}
    (steps : ClightSemantics.Steps (clightModel program runtime)
      (Clight1FunctionEntry program runtime) q traces (.returning v .stop memory)) :
    (clightSystem program runtime function).Ends x (q.rebase x.continuation) v :=
  (clightSystem_projection program runtime function).ends
    (clightMemorySystem_ends_of_externalCallsSteps (function := function) closed hk hq steps)

/-- **Lean source → C correctness across internal calls and functional external calls, with the final
memory.** When `S` is closed under calls into itself and into `E`
(`ClightSemantics.ExternalCallsClosed`) in `clightModel program runtime` with the Clight1 entry,
the calls of the external functions of `E` are functional (`ClightSemantics.ExternalsFunctional`),
`function` is in `S`, and every represented call of `function` has a run that returns a value in
a final memory that `O` relates to `f a` (the existential form over `clightMemoryRun`), every
execution of `clightMemorySystem` from a represented call with a call continuation ends, and
every outcome (returned value and final memory) at which it ends represents `f a`. `stop` says
that `I` does not depend on the continuation, and `continuation` that `O` does not either. -/
theorem totalCorrect_of_externalCallsClosed_memory {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    {function : Clight.Function} (hfunction : S function)
    {I : Inputs A (ClightCall program runtime)}
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop })
    {O : Outputs (ClightCall program runtime) B (Concrete.Value × Memory.State)}
    (continuation : ∀ x b y, O.Rep { x with continuation := .stop } b y → O.Rep x b y)
    {f : A → B} (h : ReturnsCorrectly (clightMemoryRun program runtime function) I O f) :
    TotalCorrect (clightMemorySystem program runtime function) (I.atCalls stop) O f := by
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed functional
      hfunction hx.2) ?_
  rintro a x ⟨hx, hk⟩
  obtain ⟨y, ⟨_, steps⟩, hrep⟩ := h a { x with continuation := .stop } (stop a x hx)
  exact ⟨y, clightMemorySystem_ends_of_externalCallsSteps closed hk
    (.internal (.calling (continuation := .stop) hfunction
      (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) steps,
    continuation x _ y hrep⟩

/-- **Lean source → C correctness across internal calls and functional external calls, for results
represented by a relation.** When `S` is closed under calls into itself and into `E`
(`ClightSemantics.ExternalCallsClosed`) in `clightModel program runtime` with the Clight1 entry,
the calls of the external functions of `E` are functional (`ClightSemantics.ExternalsFunctional`),
`function` is in `S`, and every represented call of `function` has a run that returns a value
that `Rep` relates to `f a` (the existential form), every execution of `clightSystem` from a
represented call with a call continuation ends, and every outcome at which it ends represents
`f a`. `stop` says that `I` does not depend on the continuation. This is
`totalCorrect_of_externalCallsClosed_memory` for the outputs pulled back along `Prod.fst`, through
`clightSystem_projection`. -/
theorem totalCorrect_of_externalCallsClosed_values {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    {function : Clight.Function} (hfunction : S function)
    {I : Inputs A (ClightCall program runtime)}
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop })
    {O : Outputs (ClightCall program runtime) B Concrete.Value}
    (continuation : ∀ x b v, O.Rep { x with continuation := .stop } b v → O.Rep x b v)
    {f : A → B} (h : ReturnsCorrectly (clightRun program runtime function) I O f) :
    TotalCorrect (clightSystem program runtime function) (I.atCalls stop) O f :=
  (clightSystem_projection program runtime function).totalCorrect
    (totalCorrect_of_externalCallsClosed_memory closed functional hfunction stop
      (O := O.comap Prod.fst) (fun x b y => continuation x b y.1) h.memory)

/-- **Lean source → C correctness across internal calls and functional external calls.**
`totalCorrect_of_externalCallsClosed_values` for the outputs
`clightOutputs program runtime out inj`. -/
theorem totalCorrect_of_externalCallsClosed {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    {function : Clight.Function} (hfunction : S function)
    {I : Inputs A (ClightCall program runtime)}
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop })
    {out : B → Concrete.Value} {inj : ∀ b b', out b = out b' → b = b'} {f : A → B}
    (h : ReturnsCorrectly (clightRun program runtime function) I
      (clightOutputs program runtime out inj) f) :
    TotalCorrect (clightSystem program runtime function) (I.atCalls stop)
      (clightOutputs program runtime out inj) f :=
  totalCorrect_of_externalCallsClosed_values closed functional hfunction stop
    (fun _ _ _ h => h) h

/-- **Closure under calls from the names of the callees.** The functions of `S` call only each other
and the functions of `T` (`ClightSemantics.CallsInto`) in `clightModel program runtime` with the Clight1
entry, when each expression that satisfies `callee` is a variable that no frame of `S` binds and that
the program, if it defines it, defines as such a function. A direct callee can resolve only through a
global of the same name when it is absent from every frame. Thus a call on an unreachable branch need
not have a declaration. This proves closure of actual calls only. Termination still requires an
independent execution witness. -/
theorem callsInto_of_resolved {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {T : Clight.Fundef → Prop} {callee : Clight.Expr → Bool}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (body : ∀ {function : Clight.Function}, S function →
      function.body.callsWithin callee = true)
    (direct : ∀ {expression : Clight.Expr}, callee expression = true →
      ∃ identifier type, expression = .variable identifier type ∧
        (∀ {function : Clight.Function}, S function →
          identifier ∉ (function.parameters ++ function.variables).map Prod.fst) ∧
        (identifier ∈ program.input.definitions.map Prod.fst → ∃ fundef,
          type = ClightSemantics.fundefType fundef ∧
          (identifier, .function fundef) ∈ program.input.definitions ∧
          ((∃ function', fundef = .internal function' ∧ S function') ∨ T fundef))) :
    ClightSemantics.CallsInto (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S T callee where
  body := body
  resolves := by
    intro function locals temps memory expression value found hS hlocals hcallee heval hfind
    obtain ⟨identifier, type, rfl, absent, resolve⟩ := direct hcallee
    obtain ⟨_, _, _, _, entry⟩ := hlocals
    have hlocal : locals identifier = none :=
      ClightSemantics.FunctionEntry1.localAbsent entry (absent hS)
    have laws := (globalEnvironmentAtEveryMemory program runtime).atMemory memory
    cases heval with
    | lvalue hl hd =>
      cases hl with
      | «local» hlookup => rw [hlocal] at hlookup; cases hlookup
      | global _ hsymbol =>
        have mem := Global.ofDefinitions_findSymbol_some_implies_name_mem
          program.input.publicNames program.input.definitions identifier _ hsymbol
        obtain ⟨fundef, rfl, member, kind⟩ := resolve mem
        have resolution := laws.functionDefinitionResolution namesNodup identifier fundef member
        cases Option.some.inj (hsymbol.symm.trans resolution.symbol)
        cases (stepFunctional program runtime).dereference_unique hd
          (laws.fundefDereference fundef resolution.block)
        cases Option.some.inj (hfind.symm.trans
          ((laws.findFunctionAtZero _).trans resolution.functionPointer))
        exact kind

/-- `callsInto_of_resolved` for the external functions of `E`. -/
theorem externalCallsClosed_of_resolved {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (body : ∀ {function : Clight.Function}, S function →
      function.body.callsWithin callee = true)
    (direct : ∀ {expression : Clight.Expr}, callee expression = true →
      ∃ identifier type, expression = .variable identifier type ∧
        (∀ {function : Clight.Function}, S function →
          identifier ∉ (function.parameters ++ function.variables).map Prod.fst) ∧
        (identifier ∈ program.input.definitions.map Prod.fst → ∃ fundef,
          type = ClightSemantics.fundefType fundef ∧
          (identifier, .function fundef) ∈ program.input.definitions ∧
          ((∃ function', fundef = .internal function' ∧ S function') ∨
            ∃ external argumentTypes resultType convention,
              fundef = .external external argumentTypes resultType convention ∧ E external))) :
    ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee :=
  (callsInto_of_resolved namesNodup body direct).externalCallsClosed

/-- **Closure under internal and external calls from the function table.** In
`clightModel program runtime` with the Clight1 entry, `S` is closed under calls into itself and
into `E` with `callee` when the definition names of the program are distinct, the bodies of the
functions of `S` satisfy `callsWithin callee`, and every expression that satisfies `callee` is a
variable `identifier` of the type of a function definition `(identifier, fundef)` of the program
whose function is an internal function of `S` or an external function of `E`, where `identifier`
is neither a parameter nor a local variable of a function of `S`. -/
theorem externalCallsClosed_of_definitions {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (body : ∀ {function : Clight.Function}, S function →
      function.body.callsWithin callee = true)
    (direct : ∀ {expression : Clight.Expr}, callee expression = true →
      ∃ identifier fundef, expression =
        .variable identifier (ClightSemantics.fundefType fundef) ∧
        (identifier, .function fundef) ∈ program.input.definitions ∧
        ((∃ function', fundef = .internal function' ∧ S function') ∨
          ∃ external argumentTypes resultType convention,
            fundef = .external external argumentTypes resultType convention ∧ E external) ∧
        ∀ {function : Clight.Function}, S function →
          identifier ∉ (function.parameters ++ function.variables).map Prod.fst) :
    ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee := by
  refine externalCallsClosed_of_resolved namesNodup body ?_
  intro expression accepted
  obtain ⟨identifier, fundef, rfl, member, kind, absent⟩ := direct accepted
  exact ⟨identifier, _, rfl, absent, fun _ => ⟨fundef, rfl, member, kind⟩⟩

/-- The function definition of the source name `name` in `program`. -/
def namedFundef (program : CheckedProgram) (name : String) : Option Clight.Fundef :=
  match program.input.definitions.lookup (LP64ClightContext.sourceIdentifier name) with
  | some (.function fundef) => some fundef
  | _ => none

/-- A function definition of `namedFundef` is a definition of `program`. -/
theorem lookup_of_namedFundef {program : CheckedProgram} {name : String}
    {fundef : Clight.Fundef} (h : namedFundef program name = some fundef) :
    program.input.definitions.lookup (LP64ClightContext.sourceIdentifier name) =
      some (.function fundef) := by
  unfold namedFundef at h
  split at h
  · cases h; assumption
  · cases h

/-- The callee predicate of `names`: a variable named by one of `names` at the type of its
definition in `program`. -/
def namedCallee (program : CheckedProgram) (names : List String) : Clight.Expr → Bool
  | .variable identifier type => names.any fun name =>
      decide (identifier = LP64ClightContext.sourceIdentifier name) &&
        match namedFundef program name with
        | some fundef => typeBeq type (ClightSemantics.fundefType fundef)
        | none => false
  | _ => false

/-- The internal functions of `program` named by `names`. -/
def NamedFunctions (program : CheckedProgram) (names : List String)
    (function : Clight.Function) : Prop :=
  ∃ name ∈ names, namedFundef program name = some (.internal function)

/-- Every name of `names` defines an internal function of `program` whose body calls only
`namedCallee program (externals ++ names)` and whose parameters and locals avoid the names of
`externals ++ names`. -/
def namesClosedCheck (program : CheckedProgram) (externals names : List String) : Bool :=
  names.all fun name => match namedFundef program name with
    | some (.internal function) =>
      function.body.callsWithin (namedCallee program (externals ++ names)) &&
        (externals ++ names).all fun callee =>
          !((function.parameters ++ function.variables).map Prod.fst).contains
            (LP64ClightContext.sourceIdentifier callee)
    | _ => false

/-- **`CallsInto` from named definitions.** If `namesClosedCheck program externals names` holds and
every name of `externals` that the program defines is a function of `T`, the internal functions named
by `names` call only each other and the functions of `T`, with the callee predicate
`namedCallee program (externals ++ names)` (`callsInto_of_resolved`). -/
theorem callsInto_of_names {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {T : Clight.Fundef → Prop}
    {externals names : List String}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (check : namesClosedCheck program externals names = true)
    (external : ∀ name ∈ externals, ∀ {fundef : Clight.Fundef},
      namedFundef program name = some fundef → T fundef) :
    ClightSemantics.CallsInto (clightModel program runtime)
      (Clight1FunctionEntry program runtime) (NamedFunctions program names) T
      (namedCallee program (externals ++ names)) := by
  have check := List.all_eq_true.mp check
  have internal : ∀ {function}, NamedFunctions program names function →
      function.body.callsWithin (namedCallee program (externals ++ names)) = true ∧
        ∀ callee ∈ externals ++ names, LP64ClightContext.sourceIdentifier callee ∉
          (function.parameters ++ function.variables).map Prod.fst := by
    rintro function ⟨name, member, hname⟩
    have h := check name member
    rw [hname] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨h.1, fun callee hcallee hmem => ?_⟩
    have hc : ((function.parameters ++ function.variables).map Prod.fst).contains
        (LP64ClightContext.sourceIdentifier callee) = true := by
      simpa using hmem
    have := h.2 callee hcallee
    rw [hc] at this
    cases this
  refine callsInto_of_resolved namesNodup (fun h => (internal h).1) ?_
  intro expression h
  cases expression with
  | «variable» identifier type =>
    obtain ⟨name, member, hname⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hname
    obtain ⟨rfl, htype⟩ := hname
    split at htype
    · rename_i fundef hfundef
      cases eq_of_typeBeq htype
      refine ⟨_, _, rfl, fun hS => (internal hS).2 name member, fun _ =>
        ⟨fundef, rfl, EndToEnd.mem_of_lookup (lookup_of_namedFundef hfundef), ?_⟩⟩
      rcases List.mem_append.mp member with member | member
      · exact .inr (external name member hfundef)
      · have h := check name member
        rw [hfundef] at h
        split at h
        · rename_i function heq
          cases heq
          exact .inl ⟨function, rfl, name, member, hfundef⟩
        · cases h
    · cases htype
  | _ => cases h

/-- **`ExternalCallsClosed` from named definitions.** If `namesClosedCheck program externals names`
holds and every name of `externals` defines an external function of `E`, the internal functions
named by `names` are closed under calls into themselves and into `E` with the callee predicate
`namedCallee program (externals ++ names)` (`callsInto_of_names`): the `ExternalCallsClosed` premise
of total correctness. -/
theorem externalCallsClosed_of_names {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {E : Clight.ExternalFunction → Prop}
    {externals names : List String}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (check : namesClosedCheck program externals names = true)
    (external : ∀ name ∈ externals, ∀ {fundef : Clight.Fundef},
      namedFundef program name = some fundef →
        ∃ function argumentTypes resultType convention,
          fundef = .external function argumentTypes resultType convention ∧ E function) :
    ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) (NamedFunctions program names) E
      (namedCallee program (externals ++ names)) :=
  (callsInto_of_names namesNodup check external).externalCallsClosed

end CertiLean.Source.Claim
