/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.ClaimCalls
public import CertiLean.Contract.Runtime.CalledExternals
public import CertiLean.Contract.Runtime.DispatcherExternals

/-!
# Total correctness at the dispatcher from Boolean checks of the calls and of the called externals

`totalCorrect_of_computes_externalCallsClosed` (`Contract.Rows.ClaimCalls`) gives total correctness for a
function of a set closed under calls into itself and into a set of functional external functions.
At the dispatcher both premises follow from Boolean checks that the kernel evaluates:

* the closure under calls, from `Source.Claim.callsClosedCheck`
  (`Source.Claim.externalCallsClosed_of_callsClosedCheck`, into `CalledExternals`);
* the functional external calls, from `Source.Claim.calledExternalsCheck` against a list
  `allowed` each member of which is a payload of the generated runtime, a release call or a
  big-number function of `lean.h`, which the dispatcher does not call
  (`EndToEnd.externalsFunctional_dispatcher_payloadReleaseBignum`, narrowed to `CalledExternals` by
  `ClightSemantics.ExternalsFunctional.mono` and `Source.Claim.mem_of_calledExternalsCheck`).

`totalCorrect_of_computes_calledExternalsCheck` holds for every program, list of identifiers and
list `allowed`. tests/CertiLeanTest/Header/ExternalCallTotal.lean instantiates every premise with
`allowed = [lean_is_scalar]` and with `allowed = [lean_is_scalar, lean_dec]`;
`Tactic.Certify.Calls.layeredTotal` instantiates it with `EndToEnd.dispatcherExternals` followed by
the big-number externals the functions call (`EndToEnd.functional_of_mem_dispatcherAllowed`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Source.Claim
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Runtime.Header.Inline

/-- **Total correctness at the dispatcher from Boolean checks of the calls and the called externals.** When
the definition names of `program` are distinct, `callsClosedCheck program functions` holds, every
external function that the functions of `functions` call is in `allowed`
(`calledExternalsCheck`), each member of `allowed` is a payload of the generated runtime, a
release call (`lean_dec`, `lean_dec_ref`) or a big-number function of `lean.h`
(`EndToEnd.BignumExternal`), `function` is the internal function that `program`
defines at a member of `functions`, and the call of `function` on `args a` at the dispatcher
`Computes` `out (f a)` for every `a`, then every execution of
`clightSystem program (dispatcher program) function` from a call on `args a` with a call
continuation, from every memory, ends, and every outcome at which it ends is `out (f a)`. -/
theorem totalCorrect_of_computes_calledExternalsCheck {A B : Type} {program : CheckedProgram}
    {functions : List Clight.Ident} {allowed : List Clight.ExternalFunction}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (closedCheck : callsClosedCheck program functions = true)
    (externalsCheck : calledExternalsCheck program functions allowed = true)
    (allowedFunctional : ∀ external ∈ allowed,
      Runtime.GeneratedRuntime.Payload external ∨ ReleaseExternal external ∨
        BignumExternal external)
    {identifier : Clight.Ident} (member : identifier ∈ functions) {function : Clight.Function}
    (lookup : program.input.definitions.lookup identifier = some (.function (.internal function)))
    {args : A → List Concrete.Value} {out : B → Concrete.Value}
    (inj : ∀ b b', out b = out b' → b = b') {f : A → B}
    (h : ∀ a, Computes program (dispatcher program) function (args a) (out (f a))) :
    TotalCorrect (clightSystem program (dispatcher program) function)
      (clightCallInputs program (dispatcher program) args)
      (clightOutputs program (dispatcher program) out inj) f :=
  totalCorrect_of_computes_externalCallsClosed
    (externalCallsClosed_of_callsClosedCheck namesNodup closedCheck)
    (ClightSemantics.ExternalsFunctional.mono
      (externalsFunctional_dispatcher_payloadReleaseBignum program program)
      fun called => allowedFunctional _ (mem_of_calledExternalsCheck externalsCheck called))
    ⟨identifier, member, lookup⟩ inj h

end CertiLean.Tactic.Header
