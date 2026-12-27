/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim

/-!
# The return of a call from every continuation, from the return from `stop`

`ReturnsAtCalls program runtime function arguments result` (the form a scalar `f.certified.total`
gives, `ReturnsAtCalls.of_totalCorrect`) states the return of the call from every call
continuation (`stop` or a caller frame); `ReturnsAt` states it from every continuation, the
sequence, loop and switch frames above the caller frame included. This file proves that the first
gives the second (`ReturnsAt.of_atCalls`), so a total gives `ReturnsAt`, and at every runtime
interface `Returns` (`Returns.of_forall_returnsAtCalls`): a total at every runtime interface whose
output relation pins the result scalar gives `Returns` of the Lean definition applied
(`Returns.of_forall_totalValue`; `Returns.of_forall_totalCorrect` at scalar outputs, the statement
of `f.certified.returnsValue`).

`ClightSemantics.Steps.rebase_returning`: a run from a calling or executing state (`State.Inner`)
that ends in the return state `.returning value .stop memory` with a defined value, rebased onto
any continuation `base` (`State.rebase`, the final `stop` of the continuation replaced by `base`),
is a run that ends in `.returning value base.callContinuation memory`. `Steps.rebase` is the same
for a call continuation `base`; for any other `base` three step cases differ while the run is in
the called function itself (its continuation has no caller frame): `return` gives
`base.callContinuation` (the end of the run), `goto` searches the label under
`base.callContinuation` and the run continues rebased onto that call continuation, and `skip` at
the end of the body returns the undefined value, which the run does not return.

Proof scope: facts of the Clight semantics, no claim about a source function, except
`Returns.of_forall_totalValue` and `Returns.of_forall_totalCorrect`, which read a total correctness total of a
Lean function (every program).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

variable {model : Model}

/-- Rebasing a continuation without a caller frame onto `base` gives a continuation whose call
continuation is that of `base`. -/
theorem Continuation.callContinuation_rebase_of_eq_stop {continuation : Continuation model}
    (top : continuation.callContinuation = .stop) (base : Continuation model) :
    (continuation.rebase base).callContinuation = base.callContinuation := by
  induction continuation with
  | stop => rfl
  | sequence _ _ ih => exact ih top
  | loopBody _ _ _ ih => exact ih top
  | loopIncrement _ _ _ ih => exact ih top
  | switch _ ih => exact ih top
  | call => exact absurd top nofun

/-- The states that a run of a called function passes through before its final return: every
executing state, every call of an internal function, and the calls of external functions and the
return states whose continuation has a caller frame. -/
def State.Inner : State model → Prop
  | .executing .. => True
  | .calling (.internal _) _ _ _ => True
  | .calling (.external ..) _ continuation _ => continuation.callContinuation ≠ .stop
  | .returning _ continuation _ => continuation.callContinuation ≠ .stop

/-- A call state pushed by a call step (its continuation a caller frame) is in `State.Inner`. -/
theorem State.inner_calling_call {function : Clight.Fundef} {arguments : List model.Value}
    {result : Option Clight.Ident} {caller : Clight.Function} {locals : LocalEnvironment model}
    {temps : TempEnvironment model} {continuation : Continuation model} {memory : model.Memory} :
    (State.calling function arguments (.call result caller locals temps continuation)
      memory).Inner := by
  cases function <;> first | trivial | exact nofun

section rebaseReturning

variable {functionEntry : FunctionEntry model} {value : model.Value} {memory : model.Memory}
  {traces : List model.Trace} {target : State model}

/-- The `return` case of `Steps.rebase_returning`: the step `stepped` of the rebased state, and
the rest of the run from the return state. -/
theorem Steps.rebase_returning_return (base : Continuation model) {function : Clight.Function}
    {statement : Clight.Statement} {continuation : Continuation model}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {start returned : model.Memory} {trace : model.Trace} {result : model.Value}
    (stepped : Step model functionEntry
      (.executing function statement (continuation.rebase base) locals temps start) trace
      (.returning result (continuation.rebase base).callContinuation returned))
    (rest : Steps model functionEntry (.returning result continuation.callContinuation returned)
      traces target)
    (final : State.returning value .stop memory = target)
    (ih : (State.returning result continuation.callContinuation returned).Inner →
      State.returning value .stop memory = target →
      Steps model functionEntry
        ((State.returning result continuation.callContinuation returned).rebase base) traces
        (.returning value base.callContinuation memory)) :
    Steps model functionEntry
      (.executing function statement (continuation.rebase base) locals temps start)
      (trace :: traces) (.returning value base.callContinuation memory) := by
  by_cases top : continuation.callContinuation = .stop
  · rw [top] at rest
    cases rest with
    | refl =>
        cases final
        rw [Continuation.callContinuation_rebase_of_eq_stop top] at stepped
        exact .single stepped
    | cons step _ => cases step
  · refine .cons ?_ (ih (by simpa [State.Inner] using top) final)
    rw [Continuation.callContinuation_rebase (fun stopped => absurd stopped top)] at stepped
    exact stepped

/-- The `skip` at the end of a body case of `Steps.rebase_returning`: with no caller frame it
returns the undefined value, so only a caller frame is left. -/
theorem Steps.rebase_returning_skipCall (base : Continuation model) {function : Clight.Function}
    {continuation : Continuation model} {locals : LocalEnvironment model}
    {temps : TempEnvironment model} {start returned : model.Memory}
    (defined : value ≠ model.undefined) (call : continuation.IsCall)
    (stepped : ∀ continuation : Continuation model, continuation.IsCall →
      Step model functionEntry (.executing function .skip continuation locals temps start)
        model.emptyTrace (.returning model.undefined continuation returned))
    (rest : Steps model functionEntry (.returning model.undefined continuation returned)
      traces target)
    (final : State.returning value .stop memory = target)
    (ih : (State.returning model.undefined continuation returned).Inner →
      State.returning value .stop memory = target →
      Steps model functionEntry
        ((State.returning model.undefined continuation returned).rebase base) traces
        (.returning value base.callContinuation memory)) :
    Steps model functionEntry
      (.executing function .skip (continuation.rebase base) locals temps start)
      (model.emptyTrace :: traces) (.returning value base.callContinuation memory) := by
  cases continuation with
  | stop =>
      cases rest with
      | refl =>
          cases final
          exact absurd rfl defined
      | cons step _ => cases step
  | call => exact .cons (stepped _ trivial) (ih nofun final)
  | _ => exact call.elim

/-- The `goto` case of `Steps.rebase_returning`: with no caller frame the label is searched under
`base.callContinuation`, and the rest of the run is rebased onto that call continuation
(`Steps.rebase`). -/
theorem Steps.rebase_returning_goto (base : Continuation model) {function : Clight.Function}
    {label : Clight.Ident} {continuation found : Continuation model}
    {statement : Clight.Statement} {locals : LocalEnvironment model}
    {temps : TempEnvironment model} {start : model.Memory}
    (hfind : findLabel label function.body continuation.callContinuation =
      some (statement, found))
    (rest : Steps model functionEntry (.executing function statement found locals temps start)
      traces target)
    (final : State.returning value .stop memory = target)
    (ih : (State.executing function statement found locals temps start).Inner →
      State.returning value .stop memory = target →
      Steps model functionEntry
        ((State.executing function statement found locals temps start).rebase base) traces
        (.returning value base.callContinuation memory)) :
    Steps model functionEntry
      (.executing function (.goto label) (continuation.rebase base) locals temps start)
      (model.emptyTrace :: traces) (.returning value base.callContinuation memory) := by
  by_cases top : continuation.callContinuation = .stop
  · have search : findLabel label function.body (Continuation.stop.rebase base.callContinuation) =
        rebaseFound base.callContinuation (findLabel label function.body .stop) :=
      findLabel_rebase _ _ _ _
    rw [top] at hfind
    rw [hfind] at search
    subst final
    refine .cons (.goto ?_) (rest.rebase (Continuation.isCall_callContinuation base))
    rw [Continuation.callContinuation_rebase_of_eq_stop top]
    exact search
  · refine .cons (.goto ?_) (ih trivial final)
    rw [Continuation.callContinuation_rebase (fun stopped => absurd stopped top), findLabel_rebase,
      hfind]
    rfl

end rebaseReturning

/-- **A run that returns a defined value to `stop` returns it from every continuation.** A run
from a state of `State.Inner` to the return state `.returning value .stop memory`, with `value`
not the undefined value of the model, rebased onto any continuation `base`, runs to
`.returning value base.callContinuation memory` with the same traces. -/
theorem Steps.rebase_returning {functionEntry : FunctionEntry model} (base : Continuation model)
    {source : State model} {traces : List model.Trace} {value : model.Value}
    {memory : model.Memory} (inner : source.Inner) (defined : value ≠ model.undefined)
    (steps : Steps model functionEntry source traces (.returning value .stop memory)) :
    Steps model functionEntry (source.rebase base) traces
      (.returning value base.callContinuation memory) := by
  generalize final : State.returning value .stop memory = target at steps
  induction steps with
  | refl state =>
      subst final
      exact absurd rfl inner
  | cons step rest ih =>
      cases step with
      | assign hlvalue hrvalue hcast hassign =>
          exact .cons (.assign hlvalue hrvalue hcast hassign) (ih trivial final)
      | setTemp heval => exact .cons (.setTemp heval) (ih trivial final)
      | call hclassify hfunction harguments hfind htype =>
          exact .cons (.call hclassify hfunction harguments hfind htype)
            (ih State.inner_calling_call final)
      | builtin harguments hexternal =>
          exact .cons (.builtin harguments hexternal) (ih trivial final)
      | sequence => exact .cons .sequence (ih trivial final)
      | skipSequence => exact .cons .skipSequence (ih trivial final)
      | continueSequence => exact .cons .continueSequence (ih trivial final)
      | breakSequence => exact .cons .breakSequence (ih trivial final)
      | ifThenElse heval hbool => exact .cons (.ifThenElse heval hbool) (ih trivial final)
      | loop => exact .cons .loop (ih trivial final)
      | skipLoopBody => exact .cons .skipLoopBody (ih trivial final)
      | continueLoopBody => exact .cons .continueLoopBody (ih trivial final)
      | breakLoopBody => exact .cons .breakLoopBody (ih trivial final)
      | skipLoopIncrement => exact .cons .skipLoopIncrement (ih trivial final)
      | breakLoopIncrement => exact .cons .breakLoopIncrement (ih trivial final)
      | returnNone hfree =>
          exact Steps.rebase_returning_return base (.returnNone hfree) rest final ih
      | returnSome heval hcast hfree =>
          exact Steps.rebase_returning_return base (.returnSome heval hcast hfree) rest final ih
      | skipCall hcall hfree =>
          exact Steps.rebase_returning_skipCall base defined hcall
            (fun _ call => .skipCall call hfree) rest final ih
      | switch heval hargument => exact .cons (.switch heval hargument) (ih trivial final)
      | skipSwitch => exact .cons .skipSwitch (ih trivial final)
      | breakSwitch => exact .cons .breakSwitch (ih trivial final)
      | continueSwitch => exact .cons .continueSwitch (ih trivial final)
      | label => exact .cons .label (ih trivial final)
      | goto hfind => exact Steps.rebase_returning_goto base hfind rest final ih
      | internalFunction hentry => exact .cons (.internalFunction hentry) (ih trivial final)
      | externalFunction hexternal =>
          exact .cons (.externalFunction hexternal) (ih inner final)
      | returnState => exact .cons .returnState (ih trivial final)

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The Clight value of a scalar is defined. -/
theorem scalarValue_ne_undefined (scalar : CertiLean.Runtime.Scalar) :
    scalarValue scalar ≠ .undefined := by
  cases scalar <;> exact nofun

/-- **The return from every call continuation is the return from every continuation.** The
return of the call from `stop` (a call continuation), rebased onto the continuation
(`ClightSemantics.Steps.rebase_returning`), is the return from that continuation, to its call
continuation. With `ReturnsAt.atCalls`, `ReturnsAtCalls` and `ReturnsAt` are equivalent. -/
theorem ReturnsAt.of_atCalls {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar}
    (returns : ReturnsAtCalls program runtime function arguments result) :
    ReturnsAt program runtime function arguments result := by
  intro initialMemory continuation
  obtain ⟨traces, finalMemory, steps⟩ := returns initialMemory .stop trivial
  exact ⟨traces, finalMemory, ClightSemantics.Steps.rebase_returning continuation
    (source := .calling (.internal function) (arguments.map scalarValue) .stop initialMemory)
    trivial (scalarValue_ne_undefined result) steps⟩

/-- **`Returns` from the return from every call continuation at every runtime interface**
(`ReturnsAt.of_atCalls` at each). A scalar `f.certified.total` at every runtime interface gives
the premise (`ReturnsAtCalls.of_totalCorrect`). -/
theorem Returns.of_forall_returnsAtCalls {program : CheckedProgram}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar}
    (returns : ∀ runtime, ReturnsAtCalls program runtime function arguments result) :
    Returns program function arguments result :=
  returns_iff_forall_returnsAt.2 fun runtime => ReturnsAt.of_atCalls (returns runtime)

/-- **A call returns the Lean definition applied, from a total at every runtime interface, at any
output relation that pins the result scalar (every program).** Let `f.certified.total` hold at every
runtime interface from the call inputs `fun a => (enc a).map scalarValue` to the outputs
`clightValueOutputs program runtime Rep _`, where every value that `Rep` relates to a result `b`
is the Clight value of the scalar `res b` (`value`). Then for every `a` the call on the scalars
`enc a` returns the scalar `res (f a)` at every runtime interface:
`ReturnsAtCalls.of_totalValue` at each one and `Returns.of_forall_returnsAtCalls`. At a tagged
result of `MemRep.nat` at an index `I[b]` of the result (`res b = .uint64 (taggedWord I[b])`,
`value` from `MemRep.nat_value Memory.empty`; `I[n] = n` at a `Nat` result, `I[b] = 0` at a type
with one value) certify states this as `f.certified.returnsValue`. -/
theorem Returns.of_forall_totalValue {A B : Type} {program : CheckedProgram}
    {function : Clight.Function} {enc : A → List CertiLean.Runtime.Scalar}
    {res : B → CertiLean.Runtime.Scalar} {Rep : B → Concrete.Value → Prop}
    {distinguishes : ∀ b b' v, Rep b v → Rep b' v → b = b'} {f : A → B}
    (value : ∀ b v, Rep b v → v = scalarValue (res b))
    (total : ∀ runtime,
      Source.Claim.TotalCorrect (Source.Claim.clightSystem program runtime function)
        (Source.Claim.clightCallInputs program runtime fun a => (enc a).map scalarValue)
        (Source.Claim.clightValueOutputs program runtime Rep distinguishes) f)
    (a : A) :
    Returns program function (enc a) (res (f a)) :=
  Returns.of_forall_returnsAtCalls fun runtime =>
    ReturnsAtCalls.of_totalValue value (total runtime) a

/-- **A call returns the Lean definition applied, from a total at every runtime interface (every
program).** Let `f.certified.total` hold at every runtime interface in the form that certify states
for scalar arguments and a scalar result (`TotalCorrect` over `clightSystem program runtime
function` from the call inputs `fun a => (enc a).map scalarValue` to the outputs
`fun b => scalarValue (res b)`). Then for every `a` the call on the scalars `enc a` returns the
scalar `res (f a)` at every runtime interface: `Returns.of_forall_totalValue` at
`Rep b v := v = scalarValue (res b)`. No `Returns` of the row is a premise; certify states this as
`f.certified.returnsValue` (`returnsValueTheorem?`), and `Returns.of_totalCorrect`, whose premise
is a `Returns` of the call, is this without its premise. -/
theorem Returns.of_forall_totalCorrect {A B : Type} {program : CheckedProgram}
    {function : Clight.Function} {enc : A → List CertiLean.Runtime.Scalar}
    {res : B → CertiLean.Runtime.Scalar}
    {inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b'} {f : A → B}
    (total : ∀ runtime,
      Source.Claim.TotalCorrect (Source.Claim.clightSystem program runtime function)
        (Source.Claim.clightCallInputs program runtime fun a => (enc a).map scalarValue)
        (Source.Claim.clightOutputs program runtime (fun b => scalarValue (res b)) inj) f)
    (a : A) :
    Returns program function (enc a) (res (f a)) :=
  Returns.of_forall_totalValue (Rep := fun b v => v = scalarValue (res b))
    (distinguishes := fun b b' _ h h' => inj b b' (h.symm.trans h')) (fun _ _ h => h) total a

end CertiLean.EndToEnd
