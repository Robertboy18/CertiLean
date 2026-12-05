/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Call.RefCount
import LeanCodegen.Simulation.Contract.Field

/-!
# Natural-literal cast to `uint32_t`

`GeneratedNatLiteralCastLaws.toNatLiteralUInt32CastAvailable`: the cast law of
generated natural literals (`ToClight/Literal.lean`) gives the `uint32_t` cast the
object-set execution uses.
-/

namespace LeanCodegen.EmitC.Simulation

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.ScalarBoxing
open LeanCodegen.EmitC.ScalarBoxingExecution

namespace GeneratedNatLiteralCastLaws

/-- Generated natural literals convert to the reconstructed `uint32_t`. -/
theorem toNatLiteralUInt32CastAvailable
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (laws : GeneratedNatLiteralCastLaws model clightContext) :
    ObjectSetExecution.NatLiteralUnsignedCastAvailable
      model clightContext := by
  intro value memory
  simpa [ScalarClight.uint32Type, RuntimeHeaderClight.uint32Type,
    InitializationHeaderClight.uint32Type] using
    laws.uint32 value memory

end GeneratedNatLiteralCastLaws

end LeanCodegen.EmitC.Simulation
