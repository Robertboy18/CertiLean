/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim

/-!
# Closure under internal calls from the function table

`ClightSemantics.CallsClosed` at `clightModel program runtime` with the Clight1 entry says that a
set `S` of internal functions is closed under calls: the bodies of `S` have no `builtin`, and
every function that a call of a body of `S` finds is an internal function of `S`.

* `callsClosed_of_definitions`: `CallsClosed` at `clightModel program runtime` from the function
  table of the program: distinct definition names, and every callee expression a variable that
  names an internal definition of a function of `S` and no parameter or local variable of `S`.

Lean source → C correctness for a function of such a set is
`Source.Claim.totalCorrect_of_externalCallsClosed` (`Source.ClaimExternal`) with no external
function, through `ClightSemantics.CallsClosed.externalCallsClosed`;
`Tactic.Header.totalCorrect_of_computes_callsClosed` gives it from a `Computes` theorem. The
determinism of such a function's executions from a call, the end of a run that returns to `stop`
rebased onto a call continuation, and total correctness are the instances with no external function of
their general forms in `Source.ClaimExternal`.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- **Closure under calls from the function table.** In `clightModel program runtime` with the
Clight1 entry, `S` is closed under calls with `callee` when the definition names of the program are
distinct, the bodies of the functions of `S` satisfy `callsWithin callee`, and every expression
that satisfies `callee` is a variable `identifier` of the function type of an internal definition
`(identifier, function')` of the program with `function'` in `S`, where `identifier` is neither a
parameter nor a local variable of a function of `S`. -/
theorem callsClosed_of_definitions {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {callee : Clight.Expr → Bool}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (body : ∀ {function : Clight.Function}, S function →
      function.body.callsWithin callee = true)
    (direct : ∀ {expression : Clight.Expr}, callee expression = true →
      ∃ identifier function', expression =
        .variable identifier (ClightSemantics.functionType function') ∧
        (identifier, .function (.internal function')) ∈ program.input.definitions ∧
        S function' ∧ ∀ {function : Clight.Function}, S function →
          identifier ∉ (function.parameters ++ function.variables).map Prod.fst) :
    ClightSemantics.CallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S callee where
  body := body
  resolves := by
    intro function locals temps memory expression value fundef hS hlocals hcallee heval hfind
    obtain ⟨identifier, function', rfl, member, hS', absent⟩ := direct hcallee
    obtain ⟨_, _, _, _, entry⟩ := hlocals
    have hlocal : locals identifier = none :=
      ClightSemantics.FunctionEntry1.localAbsent entry (absent hS)
    have laws := (globalEnvironmentAtEveryMemory program runtime).atMemory memory
    have resolution :=
      laws.functionDefinitionResolution namesNodup identifier (.internal function') member
    cases heval with
    | lvalue hl hd =>
      cases hl with
      | «local» hlookup => rw [hlocal] at hlookup; cases hlookup
      | global _ hsymbol =>
        cases Option.some.inj (hsymbol.symm.trans resolution.symbol)
        cases (stepFunctional program runtime).dereference_unique hd
          (laws.fundefDereference (.internal function') resolution.block)
        exact ⟨function', Option.some.inj (hfind.symm.trans
          ((laws.findFunctionAtZero _).trans resolution.functionPointer)), hS'⟩

end CertiLean.Source.Claim
