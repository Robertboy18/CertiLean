/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Runtime.CalledExternals
public import CertiLean.EndToEnd.Runtime.FieldEntry
public import CertiLean.Simulation.Runtime.ReturnsAt

/-!
# The field entry at every runtime that meets the helper contracts at the called externals

`EndToEnd.ReturnsFieldAtCalls.of_includesOn`: let the internal function `function` of `program`
(definition names distinct) be one of the functions at the identifiers of `functions`, a list that
passes the kernel check `Source.Claim.callsClosedCheck program functions` (the bodies call only
functions of the list and external functions, each at the type of its definition). If the call of
`function` on `arguments` returns an object whose constructor field `field` holds `lean_box(word)`
at the generated runtime `GeneratedRuntime runtime program ids` (`ReturnsFieldAtCalls`), it does
so at `runtime` itself, for every `runtime` that meets the helper contracts of the generated runtime
at the external functions that the bodies call (`GeneratedRuntime.IncludesOn
(CalledExternals program functions)`), whatever its other external calls are.

The run from `stop` at the generated runtime is a run at `runtime`
(`GeneratedRuntime.Steps.of_callsClosedCheck`), rebased onto every call continuation
(`ClightSemantics.Steps.rebase_returning`). Every checked program, list of identifiers, runtime
interface, identifier set, function, argument list, field and word.

`EndToEnd.entryProgram_runs_field` (EndToEnd/Runtime/FieldEntry.lean) takes the result:
`EndToEnd.CallChain.topEntry_runs` (CertiLeanExamples/CallChain/IncludesFor.lean) is the instance at
`top`.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim (callsClosedCheck CalledExternals DefinedFunctions)

/-- **A field return at the generated runtime is one at every runtime that meets the helper
contracts at the external functions the bodies call.** If `callsClosedCheck program functions`
holds, the definition names of `program` are distinct, `function` is a function of
`DefinedFunctions program functions` and `runtime` meets the helper contracts of
`GeneratedRuntime runtime program ids` at `CalledExternals program functions` (`IncludesOn`),
`ReturnsFieldAtCalls` at `GeneratedRuntime runtime program ids` gives `ReturnsFieldAtCalls` at
`runtime`: its run from `stop` (a call continuation) at the generated runtime is a run at
`runtime` (`GeneratedRuntime.Steps.of_callsClosedCheck`), rebased onto every call continuation
(`ClightSemantics.Steps.rebase_returning`; the returned pointer is not `undefined`). Every checked
program, list of identifiers, runtime interface, identifier set, function, argument list, field and
word. -/
theorem ReturnsFieldAtCalls.of_includesOn {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers}
    {functions : List Clight.Ident} {function : Clight.Function}
    {arguments : List CertiLean.Runtime.Scalar} {field : Nat} {word : UInt32}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (check : callsClosedCheck program functions = true)
    (includes : GeneratedRuntime.IncludesOn (CalledExternals program functions) runtime program
      ids)
    (member : DefinedFunctions program functions function)
    (returns : ReturnsFieldAtCalls program (GeneratedRuntime runtime program ids) function
      arguments field word) :
    ReturnsFieldAtCalls program runtime function arguments field word := by
  intro initialMemory continuation _
  obtain ⟨traces, finalMemory, block, steps, read⟩ := returns initialMemory .stop trivial
  exact ⟨traces, finalMemory, block,
    Steps.rebase_returning continuation (by exact trivial) (by simp [clightModel])
      (GeneratedRuntime.Steps.of_callsClosedCheck namesNodup check includes member steps), read⟩

end CertiLean.EndToEnd
