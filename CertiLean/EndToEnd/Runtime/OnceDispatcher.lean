/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.ClaimDispatcher

/-! # The cold once initializer at the dispatcher

`not_externalCall_dispatcher_fallback` shows that the dispatcher runtime has no external call
transition for the cold paths of all once helpers, since none of its six layers (closure, constructor, scalar
boxing, is-scalar, scalar set, reference counting) has one. `fallbackFunctional` uses this to prove
the externals functional on a list made of the cold initializer, the dispatcher externals and
bignum externals. `fallbackDeterministic` derives determinism of the Clight system at the dispatcher,
for an internal function named in the checked list of functions and calls with the `stop`
continuation, from distinct definition names, `callsClosedCheck` and `calledExternalsCheck` over
that list of externals. No premise concerns the memory.
-/

@[expose] public section

namespace CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- Fallback calls of the scalar and object once helpers. The dispatcher has no
transition at any of these names. An initialized read takes the other branch. -/
def onceFallback : Clight.ExternalFunction → Bool
  | .external name _ => name == OnceHeaderClight.onceColdName ||
      OnceHeaderClight.ScalarOnceKind.all.any (fun k => k.onceColdName == name)
  | _ => false

section
variable {base : Runtime.Interface} {program : CheckedProgram}
  {external : Clight.ExternalFunction} {arguments : List Value}
  {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}

/-- Closure runtime calls exclude the cold once initializer. -/
private theorem noColdClosure
    (named : onceFallback external = true)
    (call : ClosureRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    False := by
  cases call
  all_goals try distinct_externals
  all_goals exact absurd named (by decide)

/-- Constructor runtime calls exclude the cold once initializer. -/
private theorem noColdConstructor {ids : ProjectionHeaderClight.Identifiers}
    (named : onceFallback external = true)
    (call : ConstructorRuntimeLayer.Call base program ids external arguments memory trace result finalMemory) :
    False := by
  cases call
  all_goals try distinct_externals
  all_goals exact absurd named (by decide)

/-- ScalarBoxing runtime calls exclude the cold once initializer. -/
private theorem noColdScalarBoxing
    (named : onceFallback external = true)
    (call : ScalarBoxingRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    False := by
  cases call
  all_goals try cases ‹AllocatingBoxedScalar›
  all_goals try distinct_externals
  all_goals exact absurd named (by decide)

/-- IsScalar runtime calls exclude the cold once initializer. -/
private theorem noColdIsScalar
    (named : onceFallback external = true)
    (call : IsScalarRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    False := by
  cases call
  all_goals try distinct_externals
  all_goals exact absurd named (by decide)

/-- ScalarSet runtime calls exclude the cold once initializer. -/
private theorem noColdScalarSet
    (named : onceFallback external = true)
    (call : ScalarSetRuntimeLayer.Call base program external arguments memory trace result finalMemory) :
    False := by
  cases call
  all_goals try cases ‹Correspondence.ScalarFieldType›
  all_goals try distinct_externals
  all_goals exact absurd named (by decide)

/-- RefCount runtime calls exclude the cold once initializer. -/
private theorem noColdRefCount
    (named : onceFallback external = true)
    (call : RefCountRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    False := by
  cases call
  all_goals try distinct_externals
  all_goals try rcases ‹_ ∨ _› with rfl | rfl
  all_goals exact absurd named (by decide)

end

/-- None of the six dispatcher layers handles a once fallback. This also
covers a scalar result of any width. -/
theorem not_externalCall_dispatcher_fallback {program : CheckedProgram}
    {external : Clight.ExternalFunction} {arguments : List Value} {memory finalMemory : Memory.State}
    {trace : Unit} {result : Value} (named : onceFallback external = true) :
    ¬ (dispatcher program).externalCall external arguments memory trace result finalMemory := by
  intro call
  rcases externalCall_dispatcher_iff.mp call with call | call | call | call | call | call
  · exact noColdClosure named call
  · exact noColdConstructor named call
  · exact noColdScalarBoxing named call
  · exact noColdIsScalar named call
  · exact noColdScalarSet named call
  · exact noColdRefCount named call

/-- The dispatcher defines no transition for the cold initializer of a once cell.
Separate that branch of the header's call graph from executions on warm cells. -/
theorem not_externalCall_dispatcher_onceCold {program : CheckedProgram}
    {signature : Clight.Signature} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : Unit} {result : Value} :
    ¬ (dispatcher program).externalCall (.external "lean_obj_once_cold" signature)
      arguments memory trace result finalMemory :=
  not_externalCall_dispatcher_fallback rfl

/-- A syntactically reachable initializer that the dispatcher cannot execute. -/
def coldExternal : Clight.ExternalFunction → Bool
  | .external name _ => name == "lean_obj_once_cold"
  | _ => false

/-- The header may mention the cold initializer in an untaken branch.
Discharge that case by absence of a dispatcher transition, and reuse the
existing functional dispatcher proof for all other reachable externals. -/
theorem fallbackFunctional {program : CheckedProgram} {cold : Clight.ExternalFunction}
    {bigs : List Clight.ExternalFunction} (isCold : onceFallback cold = true)
    (big : bigs.all bignumExternal = true) :
    ClightSemantics.ExternalsFunctional (clightModel program (dispatcher program))
      fun e => e ∈ cold :: (dispatcherExternals ++ bigs) := by
  intro e _ _ _ _ _ _ _ _ mem call call'
  rcases List.mem_cons.mp mem with rfl | rest
  · exact absurd call (not_externalCall_dispatcher_fallback isCold)
  · exact externalsFunctional_dispatcher_payloadReleaseBignum program program
      (functional_of_mem_dispatcherAllowed big _ rest) call call'

/-- The original object helper is a once fallback. -/
private theorem of_object {cold : Clight.ExternalFunction} (h : coldExternal cold = true) :
    onceFallback cold = true := by
  unfold coldExternal at h
  split at h
  · rename_i _ name signature
    have eq : name = "lean_obj_once_cold" := eq_of_beq h
    subst name
    rfl
  · cases h

/-- The header may mention the cold initializer in an untaken branch.
Discharge that case by absence of a dispatcher transition, and reuse the
existing functional dispatcher proof for all other reachable externals. -/
theorem warmFunctional {program : CheckedProgram} {cold : Clight.ExternalFunction}
    {bigs : List Clight.ExternalFunction} (isCold : coldExternal cold = true)
    (big : bigs.all bignumExternal = true) :
    ClightSemantics.ExternalsFunctional (clightModel program (dispatcher program))
      fun e => e ∈ cold :: (dispatcherExternals ++ bigs) :=
  fallbackFunctional (of_object isCold) big

open CertiLean.Source.Claim
open CertiLean.CompCert.V318.Concrete.Laws

/-- The closed direct call graph certifies determinism at the dispatcher.
In particular this does not require that the input memory is warm. -/
theorem fallbackDeterministic {program : CheckedProgram} {functions : List Clight.Ident}
    {cold : Clight.ExternalFunction} {bigs : List Clight.ExternalFunction}
    (names : (program.input.definitions.map Prod.fst).Nodup)
    (closed : callsClosedCheck program functions = true)
    (external : calledExternalsCheck program functions
      (cold :: (dispatcherExternals ++ bigs)) = true)
    (isCold : onceFallback cold = true) (big : bigs.all bignumExternal = true)
    {identifier : Clight.Ident} (member : identifier ∈ functions) {fn : Clight.Function}
    (lookup : program.input.definitions.lookup identifier = some (.function (.internal fn))) :
    ∀ x : ClightCall program (dispatcher program), x.continuation = .stop →
      (clightSystem program (dispatcher program) fn).Deterministic x := by
  intro x stop
  exact clightSystem_deterministic_of_externalCallsClosed
    (externalCallsClosed_of_callsClosedCheck names closed)
    (ClightSemantics.ExternalsFunctional.mono (fallbackFunctional isCold big)
      fun called => mem_of_calledExternalsCheck external called)
    ⟨identifier, member, lookup⟩ (by rw [stop]; trivial)

/-- The closed direct call graph certifies determinism at the dispatcher.
In particular this does not require that the input memory is warm. -/
theorem warmDeterministic {program : CheckedProgram} {functions : List Clight.Ident}
    {cold : Clight.ExternalFunction} {bigs : List Clight.ExternalFunction}
    (names : (program.input.definitions.map Prod.fst).Nodup)
    (closed : callsClosedCheck program functions = true)
    (external : calledExternalsCheck program functions
      (cold :: (dispatcherExternals ++ bigs)) = true)
    (isCold : coldExternal cold = true) (big : bigs.all bignumExternal = true)
    {identifier : Clight.Ident} (member : identifier ∈ functions) {fn : Clight.Function}
    (lookup : program.input.definitions.lookup identifier = some (.function (.internal fn))) :
    ∀ x : ClightCall program (dispatcher program), x.continuation = .stop →
      (clightSystem program (dispatcher program) fn).Deterministic x :=
  fallbackDeterministic names closed external (of_object isCold) big member lookup

end CertiLean.EndToEnd
