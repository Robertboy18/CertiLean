/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.CallSiteFrom

/-!
# NON-VACUITY of `computes_of_callsReturnFrom`

`computes_of_callsReturnFrom` (`Runtime.Header.Inline.CallSiteFrom`) has the premises of
`computes_of_callsReturn_reader` but its body premise: after each Clight1 entry, a predicate of the
states that holds of the entry state and from which the body `CallsReturnFrom` `w`. The example
below derives `computes_of_callsReturn_reader` from it, so its premises hold wherever the older
theorem's do (every header row proved by `CallsReturn`): the body premise is met by the embedding
`CallsReturn.callsReturnFrom` at the states of the reader `var` and the entry temporaries.
-/

namespace LeanCodegenTest.Header.CallSiteFrom

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.Runtime.Header.Inline

example {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {w : (clightModel program runtime).Value}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (length_eq : function.parameters.length = arguments.length)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (reads : ∀ {x t u}, var x t = some u →
      ParameterValueMember x t u function.parameters arguments)
    (body : ∀ temps, CallsReturn program runtime function var function.body [] temps w) :
    Computes program runtime function arguments w :=
  computes_of_callsReturnFrom namesNodup byValue length_eq casted reads
    fun {_ locals entryTemps _} _ =>
      ⟨_, ⟨rfl, rfl⟩, (body entryTemps).callsReturnFrom locals⟩

end LeanCodegenTest.Header.CallSiteFrom
