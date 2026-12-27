/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Runtime.CalledExternals

/-!
# The external functions that a set of functions calls, by one kernel evaluation

`Source.Claim.CalledExternals program functions` (Contract/Runtime/CalledExternals.lean) is the
set of the external functions that `program` defines at the callee identifiers of the bodies of
`functions`. A program names that set itself, as a set `E` of its own (a disjunction of
equations: `EndToEnd.CallChain.CalledExternal`, `EndToEnd.WrapOf.CalledExternal`), whose
`GeneratedRuntime.IncludesOn E` is its runtime premise. This module proves the
equation of the two sets for every program from one kernel evaluation, so that a program gives
only the list of its external functions:

* `Source.Claim.calledExternalList program functions`: the external functions that `program`
  defines at the callee identifiers of the bodies (`calleesOf`), in order;
* `Source.Claim.mem_calledExternalList`: an external function is in it exactly when it is one of
  `CalledExternals program functions`;
* `Source.Claim.calledExternals_eq_of_check`: when `calledExternalList program functions` is
  `externals` (a kernel evaluation at a concrete program) and the members of `externals` are those
  of `E`, `CalledExternals program functions` is `E`.

With it a program's `IncludesOn E` is the premise `IncludesOn (CalledExternals program functions)`
of the general moves of a run from the generated runtime (`GeneratedRuntime.Steps.of_callsClosedCheck`,
`EndToEnd.ReturnsFieldAtCalls.of_includesOn`), and the generated runtime cut down to `E` meets it
(`GeneratedRuntime.includesOn_restrict`). `EndToEnd.CallChain.topReturnsField` and
`EndToEnd.WrapOf.wrapOfReturns_some_of_includesFor` apply it at the programs of `top`, `mid` and
`leaf` and of `wrapOf` and `wrap`. All hold for every program, list of identifiers, list of external
functions and set.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The external functions that `program` defines at the callee identifiers of the bodies of the
internal functions of `functions` (`calleesOf`), in order: one for each such callee. -/
def calledExternalList (program : CheckedProgram) (functions : List Clight.Ident) :
    List Clight.ExternalFunction :=
  (calleesOf program functions).filterMap fun identifier =>
    match program.input.definitions.lookup identifier with
    | some (.function (.external external ..)) => some external
    | _ => none

/-- **`calledExternalList` lists `CalledExternals`**: an external function is in
`calledExternalList program functions` exactly when `program` defines it at a callee identifier of
the bodies of `functions`. Every program, list of identifiers and external function. -/
theorem mem_calledExternalList {program : CheckedProgram} {functions : List Clight.Ident}
    {external : Clight.ExternalFunction} :
    external ∈ calledExternalList program functions ↔
      CalledExternals program functions external := by
  unfold calledExternalList CalledExternals
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨identifier, mem, found⟩
    refine ⟨identifier, mem, ?_⟩
    split at found
    · cases found
      exact ⟨_, _, _, ‹_›⟩
    · cases found
  · rintro ⟨identifier, mem, argumentTypes, resultType, convention, found⟩
    exact ⟨identifier, mem, by rw [found]⟩

/-- **`CalledExternals` by one kernel evaluation.** If `calledExternalList program functions` is
`externals` (`check`: at a concrete program, a kernel evaluation over its definitions) and the
members of `externals` are exactly those of `E` (`mem`), the external functions that `program`
defines at the callee identifiers of the bodies of `functions` (`CalledExternals program
functions`) are `E`. Every program, list of identifiers, list of external functions and set. -/
theorem calledExternals_eq_of_check {program : CheckedProgram} {functions : List Clight.Ident}
    {E : Clight.ExternalFunction → Prop} (externals : List Clight.ExternalFunction)
    (check : calledExternalList program functions = externals)
    (mem : ∀ external, external ∈ externals ↔ E external) :
    CalledExternals program functions = E := by
  funext external
  apply propext
  rw [← mem_calledExternalList, check]
  exact mem external

end CertiLean.Source.Claim
