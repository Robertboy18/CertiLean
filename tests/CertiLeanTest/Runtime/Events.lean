/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.EndToEnd.Runtime.CallFree
import CertiLean.EndToEnd.Runtime.Completed

/-!
# Changing a Clight model's calls and traces

Use the two APIs interchangeably on an unknown model and state.
The concrete checks also fix the order of the two runtime interfaces.
-/

namespace CertiLean.Runtime.EventsTests

open CompCert.V318 ClightSemantics Concrete

variable {model : Model} (calls : model.Calls)

example : model.Calls = model.Events := rfl

example : Model.Calls.mk calls.Trace calls.emptyTrace calls.externalCall = calls := rfl

example : model.withCalls calls = model.withEvents calls := rfl

example : Continuation.withCalls calls = Continuation.withEvents calls := rfl

example : State.withCalls calls = State.withEvents calls :=
  State.withCalls_eq_withEvents calls

/-- Changing external calls cannot change where a local jump lands,
even when the continuation is transported through the other interface. -/
example (label : Clight.Ident) (s : Clight.Statement) (k : Continuation model) :
    findLabel label s (k.withEvents calls) =
      (findLabel label s k).map fun found => (found.1, found.2.withCalls calls) :=
  findLabel_withCalls (calls := calls) label s k

example (label : Clight.Ident) (ss : Clight.LabeledStatements) (k : Continuation model) :
    findLabelInLabeled label ss (k.withCalls calls) =
      (findLabelInLabeled label ss k).map fun found => (found.1, found.2.withEvents calls) :=
  findLabelInLabeled_withCalls (calls := calls) label ss k

example (fn : Clight.Fundef) (args : List model.Value) (k : Continuation model)
    (m : model.Memory) :
    State.withCalls calls (.calling fn args k m) = .calling fn args (k.withCalls calls) m :=
  State.withCalls.eq_2 calls fn args k m

example (k : Continuation model) :
    (k.withEvents calls).callContinuation = k.callContinuation.withCalls calls :=
  Continuation.callContinuation_withCalls (calls := calls) k

example (p : CheckedProgram) (base runtime : Concrete.Runtime.Interface) :
    runtime.calls p base = EndToEnd.runtimeEvents p base runtime := rfl

example (p : CheckedProgram) (base runtime : Concrete.Runtime.Interface) :
    (clightModel p base).withCalls (runtime.calls p base) = clightModel p runtime := rfl

end CertiLean.Runtime.EventsTests
