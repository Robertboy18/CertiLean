/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Runtime.CallFree
public import CertiLean.Simulation.Concrete.InternalRun

/-!
# A run without external calls is a run at every runtime

A run of the Clight semantics depends on the runtime interface only through its external calls and
the type of its traces. So a run that calls no external function is one at every interface.

* `ClightSemantics.InternalSteps.withEvents`: an internal run moves to other traces and other external
  calls.
* `EndToEnd.CallsInternally program function`: at every runtime every run of a call of `function` to its
  return calls no external function. `CallsInternally.of_callsInto` gives it for functions that call only
  each other and functions whose calls return internally.
* `EndToEnd.CallsInternally.steps`: such a run is one at every other runtime.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

/-- An internal run (`InternalSteps`) is a run of `model.withEvents events`, with empty traces, when the
function entry of the second model contains that of the first. -/
theorem InternalSteps.withEvents {model : Model} {events : model.Events}
    {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withEvents events)}
    (entry : ∀ {function arguments memory locals temps memory'},
      functionEntry function arguments memory locals temps memory' →
        functionEntry' function arguments memory locals temps memory')
    {source target : State model} {traces : List model.Trace}
    (steps : InternalSteps model functionEntry source traces target) :
    Steps (model.withEvents events) functionEntry' (source.withEvents events)
      (traces.map fun _ => events.emptyTrace) (target.withEvents events) := by
  induction steps with
  | refl => exact .refl _
  | cons internal step _ ih => exact .cons (step.withEvents entry internal) ih

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws

/-- At every runtime, every run of a call of the C function `function` of `program`, from `stop` to its
return, calls no external function. -/
def CallsInternally (program : CheckedProgram) (function : Clight.Function) : Prop :=
  ∀ (runtime : Concrete.Runtime.Interface) {arguments : List Value} {memory final : Memory.State}
    {value : Value} {traces : List runtime.Trace},
    ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) arguments .stop memory) traces (.returning value .stop final) →
      ClightSemantics.InternalSteps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.calling (.internal function) arguments .stop memory) traces (.returning value .stop final)

/-- The functions of `S` call only each other and the functions of `T`, and every call of a function of
`T` on arguments cast to its parameter types returns by an internal run. Then every function of `S`
`CallsInternally`. -/
theorem CallsInternally.of_callsInto {program : CheckedProgram} {S : Clight.Function → Prop}
    {T : Clight.Fundef → Prop} {callee : Clight.Expr → Bool}
    (closed : ∀ runtime, ClightSemantics.CallsInto (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S T callee)
    (returns : ∀ runtime {fundef : Clight.Fundef} {arguments : List Value}, T fundef →
      ClightSemantics.CastArguments (clightModel program runtime) fundef arguments →
        ∀ memory : Memory.State, ∃ traces value final,
          ClightSemantics.InternalSteps (clightModel program runtime)
            (Clight1FunctionEntry program runtime) (.calling fundef arguments .stop memory) traces
            (.returning value .stop final))
    {function : Clight.Function} (member : S function) : CallsInternally program function :=
  fun runtime _ _ _ _ _ steps =>
    steps.internal_of_callsInto (stepFunctional program runtime) (closed runtime) (returns runtime)
      member

/-- **A call that calls no external function runs at every runtime.** A run of a call of `function` over
`runtime`, from `stop` to its return, is one over `runtime'`, also when the two have different traces. -/
theorem CallsInternally.steps {program : CheckedProgram} {function : Clight.Function}
    (internal : CallsInternally program function) {runtime : Concrete.Runtime.Interface}
    (runtime' : Concrete.Runtime.Interface) {arguments : List Value} {memory final : Memory.State}
    {value : Value} {traces : List runtime.Trace}
    (steps : ClightSemantics.Steps (clightModel program runtime)
      (Clight1FunctionEntry program runtime)
      (.calling (.internal function) arguments .stop memory) traces
      (.returning value .stop final)) :
    ClightSemantics.Steps (clightModel program runtime') (Clight1FunctionEntry program runtime')
      (.calling (.internal function) arguments .stop memory)
      (traces.map fun _ => runtime'.emptyTrace) (.returning value .stop final) :=
  (internal runtime steps).withEvents (events := runtimeEvents program runtime runtime')
    (functionEntry' := Clight1FunctionEntry program runtime')
    fun entered => ClightSemantics.FunctionEntry1.withEvents
      (events := runtimeEvents program runtime runtime') (allocator := allocator program runtime)
      entered

end CertiLean.EndToEnd
